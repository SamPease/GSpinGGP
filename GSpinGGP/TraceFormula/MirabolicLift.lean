/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.AbsFNorm
import GSpinGGP.GGP.MirabolicCentre
import GSpinGGP.Literature.GLWhittaker
import GSpinGGP.TraceFormula.ConeVolumeLower
import GSpinGGP.TraceFormula.ExplicitIntertwining

/-!
# The lift of `GL_r` to `H_Q̄`

Let `G̃ = d.G`, with subgroup `H̃` and character `ξ̃`, for a pair `W̃ ⊂ Ṽ` with isotropic flag
`Z_•` of length `r`, and let `H_Q̄ = d.auxStab`, with its projection `p` to the mirabolic group
`P_{Z'} ⊂ GL(Z') = GL_{r+1}` and its modular character `δ(y) = |det A|^{m+r}`, where `A ∈ GL_r` is
the corner of `p(y)`.

* `GGPData.mirabLift : GL_r → G̃` is the lift of `GL_r ⊂ P_{Z'}`, `GGPData.mirabWeight` is
  `δ^{-1/2}` on `GL_r`, and `GGPData.xi_mirabLift` computes `ξ̃` on the unitriangular group `N_r`.
* `GGPData.mirabLift_diagonal_mem_cone`: the diagonal torus of `GL_r` lies in the cone.
* `GGPData.modularCharacter_mirabLift_diagonal`: `δ_P(a) = δ_B(a) |det a|^{m+r}` for `a` diagonal,
  where `P` is the stabilizer of `Z_•`.
* `GGPData.exists_logNormHG_mirabLift_diagonal_le`: `σ_{H̃\G̃}(a) ≤ C (1 + ∑ |log |a_i||)`.

`mirabLift` and `mirabWeight` are stated over every local field.  Sections 2 to 4 are stated for
non-archimedean `F` because the cone and `Ξ^{H̃\G̃}` are; the formulas are the same over `ℝ` and
`ℂ`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Matrix
open scoped ComplexConjugate InnerProductSpace ENNReal Pointwise

namespace GSpinGGP

namespace GGPData

open WeakCartan

variable {F : Type} [NontriviallyNormedField F]

/-! ## 1. Definitions -/

section AnyLocalField

variable [LocalField F] (d : GGPData F)

/-- `GL_r → G̃`, `γ ↦ (1, glLift γ)`: the lift of `GL(Z' ∩ Ṽ) ⊂ P_{Z'}` to `H_Q̄ ⊂ G̃`.
Unified: every local field. -/
def mirabLift : GL (Fin d.r) F →* ↥d.G := d.auxToG.comp (d.auxLevi.comp (MonoidHom.inl _ _))

/-- `δ_{H_Q̄}(γ)^{-1/2}` for `γ ∈ GL_r`.  Unified: every local field. -/
def mirabWeight (γ : GL (Fin d.r) F) : ℝ := (√(modularCharacter (d.auxLevi (γ, 1)) : ℝ))⁻¹

/-- The lift of `γ` is the image of `(γ, 1)` in `G̃`. -/
theorem mirabLift_apply (γ : GL (Fin d.r) F) : d.mirabLift γ = d.auxToG (d.auxLevi (γ, 1)) := rfl

/-- The lift `GL_r → G̃` is continuous. -/
theorem continuous_mirabLift : Continuous d.mirabLift :=
  d.isClosedEmbedding_auxToG.continuous.comp
    (d.continuous_auxLevi.comp (continuous_id.prodMk continuous_const))

/-- `δ(γ)^{-1/2} = (|det γ|^{m+r})^{-1/2}`. -/
theorem mirabWeight_eq (γ : GL (Fin d.r) F) :
    d.mirabWeight γ = (√(absF (γ : Matrix (Fin d.r) (Fin d.r) F).det ^ (d.m + d.r)))⁻¹ := by
  rw [mirabWeight, modularCharacter_auxStab, auxLeviProj_auxLevi]

/-- For `u` unitriangular the lift lies in `H̃`. -/
theorem mirabLift_mem_H {u : GL (Fin d.r) F} (hu : u ∈ upperUnitriangularGroup (Fin d.r) F) :
    d.mirabLift u ∈ d.H := by
  rw [mirabLift_apply, auxToG_mem_H_iff, auxH_eq, Subgroup.mem_comap]
  simpa [auxLeviProj_auxLevi] using hu

/-- `ξ̃(y) = conj ψ_{-ν}(p(y))` for `y ∈ H̃ ⊂ H_Q̄`, where `ψ_{-ν}` is the generic character of
`ψ.scale (-ν)` on the unitriangular group of `GL(Z')`. -/
theorem xi_auxToG (ψ : NontrivialAddChar F) {y : ↥d.auxStab} (hy : y ∈ d.auxH)
    (hH : d.auxToG y ∈ d.H) : d.xi ψ.toAddChar ⟨d.auxToG y, hH⟩ =
      conj (glWhittakerChar (ψ.scale (-d.ν)) d.r ⟨(d.auxProj y).1, hy⟩ : ℂ) := by
  rw [d.auxH_xi ψ ⟨y, hy⟩ hH, UpperUnitriangularGroup.adjacentChar_apply, glWhittakerChar_apply,
    NontrivialAddChar.scale_apply]
  change ((ψ.toAddChar _ : Circle) : ℂ) = conj ((ψ.toAddChar _ : Circle) : ℂ)
  rw [← Circle.coe_inv_eq_conj, Circle.coe_inj, ← AddChar.map_neg_eq_inv]
  rw [Units.val_neg, neg_mul, neg_neg, Finset.mul_sum]

/-- `ξ̃(mirabLift u)` is conjugate to the generic character of `ψ.scale (-ν)` at `u`. -/
theorem xi_mirabLift (ψ : NontrivialAddChar F) {u : GL (Fin d.r) F}
    (hu : u ∈ upperUnitriangularGroup (Fin d.r) F)
    (hu' : leftCornerGL u 0 ∈ upperUnitriangularGroup (Fin (d.r + 1)) F) :
    d.xi ψ.toAddChar ⟨d.mirabLift u, d.mirabLift_mem_H hu⟩ =
      conj (glWhittakerChar (ψ.scale (-d.ν)) d.r ⟨_, hu'⟩ : ℂ) := by
  have h0 : (d.auxProj (d.auxLevi (u, 1))).1 = leftCornerGL u 0 :=
    congrArg Prod.fst (d.auxProj_auxLevi u 1)
  refine (d.xi_auxToG ψ (d.auxToG_mem_H_iff.1 (d.mirabLift_mem_H hu)) _).trans ?_
  congr 3
  exact Subtype.ext h0

/-! ## 2. The diagonal torus of `GL_r` in the cone -/

private theorem fst_mirabLift (γ : GL (Fin d.r) F) : d.fst (d.mirabLift γ) = 1 := by
  rw [mirabLift_apply, fst_auxToG, auxProj_auxLevi]

private theorem snd_mirabLift (γ : GL (Fin d.r) F) :
    d.snd (d.mirabLift γ) = glLift d.nondeg_QV d.isHypFrame_flag γ := by
  rw [mirabLift_apply, snd_auxToG, coe_auxLevi, map_one, mul_one]

/-- The lift of `GL_r` acts trivially on `W̃`. -/
theorem Pbar_mirabLift_fst (γ : GL (Fin d.r) F) : (d.Pbar (d.mirabLift γ)).1 = 1 :=
  Subtype.ext ((congrArg (specP d.QW) (d.fst_mirabLift γ)).trans (map_one _))

end AnyLocalField

section Ultrametric

variable [LocalField F] [IsUltrametricDist F] (d : GGPData F)

/-- `a ∈ GL_r` diagonal acts on `Ṽ` by `a(τ)`, `τ_j = a_{r-1-j}`. -/
theorem Pbar_mirabLift_diagonal_snd (a : Fin d.r → Fˣ) :
    ((d.Pbar (d.mirabLift (GeneralLinearGroup.diagonal a))).2 : d.V ≃ₗ[F] d.V) =
      d.torusZ (a ∘ Fin.rev) := by
  rw [Pbar_snd, snd_mirabLift]
  have hE : ∀ k : Fin d.r, specP d.QV (glLift d.nondeg_QV d.isHypFrame_flag
      (GeneralLinearGroup.diagonal a)) (d.flagE k) = (a k : F) • d.flagE k := fun k => by
    rw [specP_glLift_e, Finset.sum_eq_single k (fun i _ hi => by
      simp [GeneralLinearGroup.diagonal, hi]) (by simp)]
    simp [GeneralLinearGroup.diagonal]
  have hF : ∀ k : Fin d.r, specP d.QV (glLift d.nondeg_QV d.isHypFrame_flag
      (GeneralLinearGroup.diagonal a)) (d.zV ((k : ℕ) - (d.r : ℤ))) =
        (a k : F)⁻¹ • d.zV ((k : ℕ) - (d.r : ℤ)) := fun k => by
    have h2 : (2 * (d.ν : F))⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero d.ν.ne_zero)
    have h := specP_glLift_f d.nondeg_QV d.isHypFrame_flag (GeneralLinearGroup.diagonal a) k
    rw [Finset.sum_eq_single k (fun i _ hi => by
      simp [GeneralLinearGroup.diagonal, hi.symm]) (by simp)] at h
    rw [flagF, map_smul, smul_comm] at h
    refine (smul_right_injective _ h2 h).trans ?_
    simp [GeneralLinearGroup.diagonal]
  refine LinearEquiv.toLinearMap_injective (d.stdBasis.ext fun j => ?_)
  change specP d.QV _ (d.stdBasis j) = d.torusZ _ (d.stdBasis j)
  rcases j with j | i
  · rw [stdBasis_inl, specP_glLift_of_mem _ _ _ (d.inl_mem_orthFrame _), torusZ_apply]
    exact Prod.ext rfl (funext fun _ => (mul_zero _).symm)
  · rw [stdBasis_inr]
    rcases lt_trichotomy (i : ℕ) d.r with h | h | h
    · rw [hF ⟨i, h⟩, show ((i : ℕ) : ℤ) - d.r = -(((Fin.rev ⟨i, h⟩ : Fin d.r) : ℕ) + 1 : ℤ) by
        simp only [Fin.val_rev]; omega, torusZ_zV_neg]
      simp
    · rw [show ((i : ℕ) : ℤ) - d.r = 0 by omega,
        specP_glLift_of_mem _ _ _ d.zV_zero_mem_orthFrame,
        d.torusZ_zV (a ∘ Fin.rev) (j := 0) (by simp)]
      simp [torusCoeff]
    · have hk : 2 * d.r - i < d.r := by omega
      have hz : d.zV ((i : ℕ) - (d.r : ℤ)) = d.flagE ⟨2 * d.r - i, hk⟩ := by
        rw [flagE]; congr 1; simp only; omega
      rw [hz, hE, flagE, show ((d.r : ℤ) - ((2 * d.r - i : ℕ) : ℤ)) =
        ((Fin.rev ⟨2 * d.r - i, hk⟩ : Fin d.r) : ℕ) + 1 by simp only [Fin.val_rev]; omega,
        torusZ_zV_add_one]
      simp

/-- **The diagonal torus of `GL_r` lies in the cone.** -/
theorem mirabLift_diagonal_mem_cone {n l : ℕ} {b : Module.Basis (Fin n) F d.V0}
    (hb : IsOrthoBasis d.Q0 b) (hf : IsFrame d.Q0 b (d.Q0 d.z00) l) (a : Fin d.r → Fˣ) :
    d.mirabLift (GeneralLinearGroup.diagonal a) ∈ d.cone hb hf := by
  refine ⟨_, _, a ∘ Fin.rev, inChamber_replicate_one n l 1, inChamber_replicate_one n l 0, ?_, ?_⟩
  · rw [multiTorus_replicate_one, Pbar_mirabLift_fst]
    exact (map_one _).trans inv_one.symm
  · rw [multiTorus_replicate_one, Pbar_mirabLift_diagonal_snd, inv_one, map_one, mul_one]

/-! ## 3. Modular characters -/

/-- **`δ_P(a) = δ_B(a) |det a|^{m+r}`** for `a ∈ GL_r` diagonal. -/
theorem modularCharacter_mirabLift_diagonal (a : Fin d.r → Fˣ)
    (ha : d.mirabLift (GeneralLinearGroup.diagonal a) ∈ d.flagLeviZ.M) :
    (modularCharacter (⟨_, d.flagLeviZ.isLevi.le ha⟩ : ↥d.flagLeviZ.P) : ℝ) =
      diagModulus a * ∏ i, absF (a i : F) ^ (d.m + d.r) := by
  rw [d.modularCharacter_flagLeviZ_torusZ ha (d.Pbar_mirabLift_diagonal_snd a)]
  have hp : 0 < ∏ i : Fin d.r, absF (a i : F) ^ (i : ℕ) :=
    Finset.prod_pos fun i _ => pow_pos (absF_pos (a i).ne_zero) _
  refine mul_right_cancel₀ hp.ne' ?_
  rw [mul_right_comm, diagModulus_mul_prod_pow,
    ← Equiv.prod_comp Fin.revPerm fun j : Fin d.r =>
      absF (((a ∘ Fin.rev) j : Fˣ) : F) ^ (d.m + 1 + 2 * (j : ℕ)), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, ← pow_add]
  congr 1
  omega

omit [IsUltrametricDist F] in
/-- `δ^{-1/2}` is multiplicative. -/
theorem mirabWeight_mul (γ γ' : GL (Fin d.r) F) :
    d.mirabWeight (γ * γ') = d.mirabWeight γ * d.mirabWeight γ' := by
  have h : d.auxLevi (γ * γ', 1) = d.auxLevi (γ, 1) * d.auxLevi (γ', 1) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one]
  rw [mirabWeight, h, map_mul, NNReal.coe_mul, Real.sqrt_mul NNReal.zero_le_coe, mul_inv]; rfl

omit [IsUltrametricDist F] in
/-- `δ^{-1/2} > 0`. -/
theorem mirabWeight_pos (γ : GL (Fin d.r) F) : 0 < d.mirabWeight γ :=
  inv_pos.2 (Real.sqrt_pos.2 (modularCharacterFun_pos _))

omit [IsUltrametricDist F] in
/-- `δ^{-1/2}` on the diagonal torus. -/
theorem mirabWeight_diagonal (a : Fin d.r → Fˣ) :
    d.mirabWeight (GeneralLinearGroup.diagonal a) =
      (√(∏ i, absF (a i : F) ^ (d.m + d.r)))⁻¹ := by
  rw [mirabWeight_eq, Finset.prod_pow, ← absF_prod]
  congr 5
  simp [GeneralLinearGroup.diagonal]

omit [IsUltrametricDist F] in
/-- `δ^{-1/2}` is continuous. -/
theorem continuous_mirabWeight : Continuous d.mirabWeight :=
  (Real.continuous_sqrt.comp (NNReal.continuous_coe.comp
    (TauCeti.continuous_modularCharacter.comp (d.continuous_auxLevi.comp
      (continuous_id.prodMk continuous_const))))).inv₀ fun _ =>
        (Real.sqrt_pos.2 (modularCharacterFun_pos _)).ne'

/-- `γ ↦ H̃ γ A_G̃` is invariant under `N_r` on the left. -/
theorem mkHG_mirabLift_mul {u : GL (Fin d.r) F} (hu : u ∈ upperUnitriangularGroup (Fin d.r) F)
    (γ : GL (Fin d.r) F) : d.mkHG (d.mirabLift (u * γ)) = d.mkHG (d.mirabLift γ) :=
  ((d.mkHG_eq_mkHG_iff _ _).2 ⟨_, d.mirabLift_mem_H hu, 1, one_mem _, by
    rw [map_mul, mul_one]⟩).symm

omit [IsUltrametricDist F] in
/-- `δ^{-1/2}` is left invariant under the unitriangular group. -/
theorem mirabWeight_mul_left {u : GL (Fin d.r) F} (hu : u ∈ upperUnitriangularGroup (Fin d.r) F)
    (γ : GL (Fin d.r) F) : d.mirabWeight (u * γ) = d.mirabWeight γ := by
  have h := d.modularCharacter_auxH ⟨d.auxLevi (u, 1), d.auxToG_mem_H_iff.1 (d.mirabLift_mem_H hu)⟩
  rw [mirabWeight_mul, mirabWeight, h]
  simp

omit [IsUltrametricDist F] in
/-- `δ^{-1/2} = 1` on compact subgroups. -/
theorem mirabWeight_eq_one_of_mem_isCompact {K₁ : Subgroup (GL (Fin d.r) F)}
    (hc : IsCompact (K₁ : Set (GL (Fin d.r) F))) {k : GL (Fin d.r) F} (hk : k ∈ K₁) :
    d.mirabWeight k = 1 := by
  have h : modularCharacter (d.auxLevi (k, 1)) = 1 :=
    TauCeti.modularCharacter_eq_one_of_mem_of_isCompact
      (K := K₁.map (d.auxLevi.comp (MonoidHom.inl _ _)))
      (hc.image (d.continuous_auxLevi.comp (continuous_id.prodMk continuous_const))) ⟨k, hk, rfl⟩
  simp [mirabWeight, h]

/-! ## 4. The log-norm on the diagonal torus -/

/-- `σ_{H̃\G̃}(a) ≤ C (1 + ∑ |log |a_i||)` on the diagonal torus of `GL_r`. -/
theorem exists_logNormHG_mirabLift_diagonal_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin d.r → Fˣ,
    d.logNormHG (d.mkHG (d.mirabLift (GeneralLinearGroup.diagonal a))) ≤ C * diagLogNorm a := by
  obtain ⟨C, hC, h⟩ := d.exists_logNorm_scalars_mul_le
  obtain ⟨κ, hκ, hκ'⟩ := exists_absF_eq_rpow (F := F)
  refine ⟨C * (1 + κ⁻¹), by positivity, fun a => ?_⟩
  set x := d.mirabLift (GeneralLinearGroup.diagonal a)
  obtain ⟨z, hz, hzx⟩ := h x
  -- remove the scalar `z`
  have h1 : d.logNormHG (d.mkHG x) ≤ C * d.logNormSO (d.Pbar x) :=
    (d.logNormHG_mkHG_le_logNormModAG x).trans
      ((d.logNormModSub_mul_left d.AG (d.scalars_le_AG hz) x).symm.trans_le
        ((d.logNormModSub_le d.AG _).trans hzx))
  -- `|log ‖a_i‖| ≤ S`
  set S := κ⁻¹ * ∑ i, |Real.log (absF (a i : F))| with hS
  have hS0 : 0 ≤ S := by positivity
  have hle : ∀ i, |Real.log ‖(a i : F)‖| ≤ S := fun i => by
    have hlog : |Real.log ‖(a i : F)‖| = κ⁻¹ * |Real.log (absF (a i : F))| := by
      rw [hκ' _ (a i).ne_zero, Real.log_rpow (norm_pos_iff.2 (a i).ne_zero), abs_mul,
        abs_of_pos hκ, inv_mul_cancel_left₀ hκ.ne']
    rw [hlog, hS]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i =>
      |Real.log (absF (a i : F))|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (by positivity)
  have hexp : ∀ i, ‖(a i : F)‖ ≤ Real.exp S ∧ ‖(((a i)⁻¹ : Fˣ) : F)‖ ≤ Real.exp S := fun i => by
    have h0 := norm_pos_iff.2 (a i).ne_zero
    have h2 := abs_le.1 (hle i)
    refine ⟨(Real.log_le_iff_le_exp h0).1 h2.2, ?_⟩
    rw [Units.val_inv_eq_inv_val, norm_inv, ← Real.log_le_iff_le_exp (inv_pos.2 h0), Real.log_inv]
    linarith
  have hE : 1 ≤ Real.exp S := Real.one_le_exp hS0
  have hn : d.logNormSO (d.Pbar x) ≤ 1 + S := by
    rw [logNormSO, Pbar_mirabLift_fst, Pbar_mirabLift_diagonal_snd]
    refine add_le_add_right ((Real.log_le_iff_le_exp (lt_max_of_lt_left
      (one_pos.trans_le (one_le_glMaxNorm _)))).2 (max_le ?_
        (d.glMaxNorm_torusZ_le _ hE fun j => hexp _))) _
    exact glMaxNorm_le_of_bound _ hE (fun v => le_mul_of_one_le_left (norm_nonneg _) hE)
      fun v => by
        rw [OneMemClass.coe_one, inv_one]
        exact le_mul_of_one_le_left (norm_nonneg _) hE
  calc _ ≤ C * (1 + S) := h1.trans (mul_le_mul_of_nonneg_left hn hC)
    _ ≤ C * ((1 + κ⁻¹) * diagLogNorm a) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        have h4 : 0 ≤ ∑ i, |Real.log (absF (a i : F))| := by positivity
        have h5 : 0 < κ⁻¹ := inv_pos.2 hκ
        rw [hS, diagLogNorm]
        nlinarith
    _ = _ := by ring

end Ultrametric

end GGPData

end GSpinGGP
