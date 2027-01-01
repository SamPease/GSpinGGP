/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.AbsFNorm
import GSpinGGP.GGP.MirabolicCentre
import GSpinGGP.HarmonicAnalysis.WhittakerIntegrability
import GSpinGGP.TraceFormula.ConeVolumeLower
import GSpinGGP.TraceFormula.ExplicitIntertwining
import GSpinGGP.TraceFormula.TemperedAsymptotics

/-!
# The Whittaker expansion over the mirabolic group (Thesis, proof of Prop. 9.3.7)

Let `G̃ = d.G`, with subgroup `H̃` and character `ξ̃`, for a pair `W̃ ⊂ Ṽ` with isotropic flag
`Z_•` of length `r`, and let `H_Q̄ = d.auxStab`, with its projection `p` to the mirabolic group
`P_{Z'} ⊂ GL(Z') = GL_{r+1}` and its modular character `δ(y) = |det A|^{m+r}`, where `A ∈ GL_r` is
the corner of `p(y)`.

* `GGPData.mirabLift : GL_r → G̃` is the lift of `GL_r ⊂ P_{Z'}`, `GGPData.mirabWeight` is
  `δ^{-1/2}` on `GL_r`, and `GGPData.xi_mirabLift` computes `ξ̃` on the unitriangular group `N_r`.
* `GGPData.modularCharacter_mirabLift_diagonal`: `δ_P(a) = δ_B(a) |det a|^{m+r}` for `a` diagonal,
  where `P` is the stabilizer of `Z_•`.
* `GGPData.exists_xiHG_mirabLift_le` and `GGPData.lintegral_whittakerFn_mul_xiHG_lt_top`:
  `∫_{N_r\GL_r} |W(γ)| Ξ^{H̃\G̃}(γ) σ(γ)^N δ(γ)^{-1/2} dγ < ∞` for the Whittaker functions `W` of a
  tempered representation of `GL_{r+1}`.

The argument is that of Beuzart-Plessis, Astérisque 418, (7.4.12)-(7.4.18), pp. 174-180, for
unitary groups; the facts on `GL_{r+1}` are those of `Literature/GLWhittaker.lean`.

The functions `f` on `G̃` are equivariant under the full split centre `A_G̃ = d.AG`, as the
coefficients of a representation with a central character are.

The definitions are stated over every local field.  The estimates are the non-archimedean half of
Beuzart-Plessis's argument.  Over `ℝ` (pp. 176-180) his Lemma B.2.1 replaces Waldspurger's
Lemme 3.7(i), the Schwartz space `𝒞` replaces the functions of compact support, and the Kirillov
statement is the one named in the docstring of `waldspurger2010_kirillov`.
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

theorem mirabLift_apply (γ : GL (Fin d.r) F) : d.mirabLift γ = d.auxToG (d.auxLevi (γ, 1)) := rfl

theorem continuous_mirabLift : Continuous d.mirabLift :=
  d.isClosedEmbedding_auxToG.continuous.comp
    (d.continuous_auxLevi.comp (continuous_id.prodMk continuous_const))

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
  rw [← Circle.coe_inv_eq_conj, Circle.coe_inj, ← AddChar.map_neg_eq_inv, Units.val_neg, neg_mul,
    neg_neg, Finset.mul_sum]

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

/-- `𝒫²_{w,w'}(f) = ∫_{H_Q̄/F^×} f(y) (w, μ(p(y))w') δ(y)^{1/2} d_L y`, where `p : H_Q̄ → P_{Z'}`.
Unified: every local field. -/
def mirabolicIntegral (μ : UnitaryRep (GL (Fin (d.r + 1)) F)) (w w' : μ.H) (f : ↥d.G → ℂ) : ℂ :=
  ∫ q : d.auxBar, f (d.auxToG (Quotient.out q)) *
    ⟪μ.ρ (d.auxProj (Quotient.out q)).1 w', w⟫_ℂ * ((√(modularCharacter q : ℝ) : ℝ) : ℂ) ∂haar

/-! ## 2. The diagonal torus of `GL_r` in the cone -/

theorem fst_mirabLift (γ : GL (Fin d.r) F) : d.fst (d.mirabLift γ) = 1 := by
  rw [mirabLift_apply, fst_auxToG, auxProj_auxLevi]

theorem snd_mirabLift (γ : GL (Fin d.r) F) :
    d.snd (d.mirabLift γ) = glLift d.nondeg_QV d.isHypFrame_flag γ := by
  rw [mirabLift_apply, snd_auxToG, coe_auxLevi, map_one, mul_one]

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

/-- The split torus with all coordinates `1` is trivial. -/
private theorem multiTorus_replicate_one {n l : ℕ} {b : Module.Basis (Fin n) F d.V0}
    (hb : IsOrthoBasis d.Q0 b) {ν : F} (hf : IsFrame d.Q0 b ν l) (k : ℕ) :
    ∀ j, multiTorus hb hf j (List.replicate k 1) = 1 := by
  induction k with
  | zero => exact fun j => rfl
  | succ k ih =>
    intro j
    have h := levelTorus_mul hb hf j 1 1
    rw [List.replicate_succ, multiTorus_cons, ih, one_mul]
    exact mul_eq_left.1 (h.symm.trans (by rw [mul_one]))

omit [LocalField F] [IsUltrametricDist F] in
private theorem inChamber_replicate_one (n l j : ℕ) :
    InChamber (F := F) n l j (List.replicate (numPairs l j) 1) := by
  refine ⟨List.length_replicate, List.pairwise_replicate.2 (Or.inr (by simp)), fun _ t ht => ?_⟩
  rw [List.eq_of_mem_replicate ht]; simp

/-- **The diagonal torus of `GL_r` lies in the cone.** -/
theorem mirabLift_diagonal_mem_cone {n l : ℕ} {b : Module.Basis (Fin n) F d.V0}
    (hb : IsOrthoBasis d.Q0 b) (hf : IsFrame d.Q0 b (d.Q0 d.z00) l) (a : Fin d.r → Fˣ) :
    d.mirabLift (GeneralLinearGroup.diagonal a) ∈ d.cone hb hf := by
  refine ⟨_, _, a ∘ Fin.rev, inChamber_replicate_one n l 1, inChamber_replicate_one n l 0, ?_, ?_⟩
  · rw [multiTorus_replicate_one, Pbar_mirabLift_fst]
    exact (map_one _).trans inv_one.symm
  · rw [multiTorus_replicate_one, Pbar_mirabLift_diagonal_snd, inv_one, map_one, mul_one]

/-! ## 3. Modular characters -/

/-- The exponents of the modular character of `P`: `dim W + 1 + 2 j` at `z_{j+1}`. -/
private theorem wtModExp_stdWt (j : Fin d.r) :
    wtModExp d.stdWt ((j : ℤ) + 1) = d.m + 1 + 2 * (j : ℕ) := by
  have hj := j.isLt
  have key : ∀ (p : ℤ → Prop) [DecidablePred p], Fintype.card {i // p (d.stdWt i)} =
      (if p 0 then d.m else 0) +
        (Finset.univ.filter fun i : Fin (2 * d.r + 1) => p ((i : ℤ) - d.r)).card := fun p _ => by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type, Finset.card_filter]
    refine congrArg₂ (· + ·) ?_ rfl
    by_cases h : p 0
    · exact (Finset.sum_congr rfl fun i _ => ite_eq_left h).trans (by simp [h])
    · exact (Finset.sum_congr rfl fun i _ => ite_eq_right h).trans (by simp [h])
  have h1 : (Finset.univ.filter fun i : Fin (2 * d.r + 1) => (i : ℤ) - d.r = 0) =
      {⟨d.r, by omega⟩} := by
    ext i; simp only [Finset.mem_filter_univ, Finset.mem_singleton, Fin.ext_iff]; omega
  have h2 : (Finset.univ.filter fun i : Fin (2 * d.r + 1) => (i : ℤ) - d.r = (j : ℤ) + 1) =
      {⟨d.r + j + 1, by omega⟩} := by
    ext i; simp only [Finset.mem_filter_univ, Finset.mem_singleton, Fin.ext_iff]; omega
  have h3 : (Finset.univ.filter fun i : Fin (2 * d.r + 1) =>
      0 < (i : ℤ) - d.r ∧ (i : ℤ) - d.r < (j : ℤ) + 1) =
      Finset.Ioo ⟨d.r, by omega⟩ ⟨d.r + j + 1, by omega⟩ := by
    ext i; simp only [Finset.mem_filter_univ, Finset.mem_Ioo, Fin.lt_def]; omega
  rw [wtModExp, key (· = 0), key (· = (j : ℤ) + 1), key fun x => 0 < x ∧ x < (j : ℤ) + 1,
    h1, h2, h3]
  simp only [Finset.card_singleton, Fin.card_Ioo, ite_true, lt_irrefl, false_and, ite_false]
  rw [ite_eq_right (by omega)]
  omega

/-- **`δ_P(a) = ∏_j |τ_j|^{m+1+2j}`** for `a ∈ A(F)` acting on `Ṽ` by `a(τ)`, where `P` is the
stabilizer of `Z_•`. -/
theorem modularCharacter_flagLeviZ_torusZ {a : ↥d.G} (ha : a ∈ d.flagLeviZ.M) {τ : Fin d.r → Fˣ}
    (ha₂ : ((d.Pbar a).2 : d.V ≃ₗ[F] d.V) = d.torusZ τ) :
    (modularCharacter (⟨a, d.flagLeviZ.isLevi.le ha⟩ : ↥d.flagLeviZ.P) : ℝ) =
      ∏ j : Fin d.r, absF (τ j : F) ^ (d.m + 1 + 2 * (j : ℕ)) := by
  rw [d.flagLeviZ.modularCharacter_flagStab_eq_prod_wtDet ⟨a, ha⟩]
  have : IsEmpty (Fin d.flagLeviZ.FW.len) := inferInstanceAs (IsEmpty (Fin 0))
  rw [Fintype.prod_empty, one_mul]
  refine Finset.prod_congr rfl fun (j : Fin d.r) _ => congrArg₂ (fun x k => absF x ^ k) ?_
    (d.wtModExp_stdWt j)
  rw [wtDet_apply]
  refine (det_wtBlock_of_diag (b := d.stdBasis) (wt := d.stdWt)
    (s := Sum.elim (fun _ => 1) fun i => (d.torusCoeff τ i : F)) (fun i => ?_) _).trans ?_
  · change specP d.QV (d.snd a) _ = _
    rw [show specP d.QV (d.snd a) = d.torusZ τ from ha₂]
    rcases i with i | i
    · rw [stdBasis_inl, torusZ_apply]
      rw [Sum.elim_inl, one_smul]
      exact Prod.ext rfl (funext fun _ => mul_zero _)
    · rw [stdBasis_inr]; exact d.torusZ_zV_fin τ i
  · have hj := j.isLt
    rw [Fintype.prod_sum_type,
      Finset.prod_eq_one (fun i _ => ite_eq_right (by simp [stdWt]; omega)),
      one_mul, Finset.prod_eq_single ⟨d.r + j + 1, by omega⟩ (fun i _ hi => ite_eq_right fun h => hi
        (Fin.ext (by simp only [stdWt, Sum.elim_inr] at h; simp only; omega))) (by simp),
      ite_eq_left (by simp [stdWt]; omega), Sum.elim_inr, torusCoeff_pos]

omit [IsUltrametricDist F] in
/-- `δ_B(a) = ∏ |a_i|^{n-1-i} / ∏ |a_i|^i` on the diagonal torus of `GL_n`. -/
private theorem diagModulus_eq {n : ℕ} (a : Fin n → Fˣ) :
    diagModulus a * ∏ i : Fin n, absF (a i : F) ^ (i : ℕ) =
      ∏ i : Fin n, absF (a i : F) ^ (n - 1 - i) := by
  have h0 : ∀ i, absF (a i : F) ≠ 0 := fun i => (absF_pos (a i).ne_zero).ne'
  have h : ∏ i : Fin n, absF (a i : F) ^ (i : ℕ) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, absF (a j : F) := by
    rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun j => Finset.Iio j) (by simp)]
    exact Finset.prod_congr rfl fun i _ => by rw [Finset.prod_const, Fin.card_Iio]
  rw [h, diagModulus, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => div_mul_cancel₀ _ (h0 j),
    Finset.prod_const, Fin.card_Ioi]

/-- **`δ_P(a) = δ_B(a) |det a|^{m+r}`** for `a ∈ GL_r` diagonal. -/
theorem modularCharacter_mirabLift_diagonal (a : Fin d.r → Fˣ)
    (ha : d.mirabLift (GeneralLinearGroup.diagonal a) ∈ d.flagLeviZ.M) :
    (modularCharacter (⟨_, d.flagLeviZ.isLevi.le ha⟩ : ↥d.flagLeviZ.P) : ℝ) =
      diagModulus a * ∏ i, absF (a i : F) ^ (d.m + d.r) := by
  rw [d.modularCharacter_flagLeviZ_torusZ ha (d.Pbar_mirabLift_diagonal_snd a)]
  have hp : 0 < ∏ i : Fin d.r, absF (a i : F) ^ (i : ℕ) :=
    Finset.prod_pos fun i _ => pow_pos (absF_pos (a i).ne_zero) _
  refine mul_right_cancel₀ hp.ne' ?_
  rw [mul_right_comm, diagModulus_eq,
    ← Equiv.prod_comp Fin.revPerm fun j : Fin d.r =>
      absF (((a ∘ Fin.rev) j : Fˣ) : F) ^ (d.m + 1 + 2 * (j : ℕ)), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, ← pow_add]
  congr 1
  omega

omit [IsUltrametricDist F] in
theorem mirabWeight_mul (γ γ' : GL (Fin d.r) F) :
    d.mirabWeight (γ * γ') = d.mirabWeight γ * d.mirabWeight γ' := by
  have h : d.auxLevi (γ * γ', 1) = d.auxLevi (γ, 1) * d.auxLevi (γ', 1) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one]
  rw [mirabWeight, h, map_mul, NNReal.coe_mul, Real.sqrt_mul NNReal.zero_le_coe, mul_inv]; rfl

omit [IsUltrametricDist F] in
theorem mirabWeight_pos (γ : GL (Fin d.r) F) : 0 < d.mirabWeight γ :=
  inv_pos.2 (Real.sqrt_pos.2 (modularCharacterFun_pos _))

omit [IsUltrametricDist F] in
theorem mirabWeight_diagonal (a : Fin d.r → Fˣ) :
    d.mirabWeight (GeneralLinearGroup.diagonal a) =
      (√(∏ i, absF (a i : F) ^ (d.m + d.r)))⁻¹ := by
  rw [mirabWeight_eq, Finset.prod_pow, ← absF_prod]
  congr 5
  simp [GeneralLinearGroup.diagonal]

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
  have hlog : ∀ i, |Real.log ‖(a i : F)‖| = κ⁻¹ * |Real.log (absF (a i : F))| := fun i => by
    rw [hκ' _ (a i).ne_zero, Real.log_rpow (norm_pos_iff.2 (a i).ne_zero), abs_mul, abs_of_pos hκ,
      inv_mul_cancel_left₀ hκ.ne']
  set S := κ⁻¹ * ∑ i, |Real.log (absF (a i : F))| with hS
  have hS0 : 0 ≤ S := by positivity
  have hle : ∀ i, |Real.log ‖(a i : F)‖| ≤ S := fun i => by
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
  have hb : ∀ τ : Fin d.r → Fˣ,
      (∀ i, ‖(τ i : F)‖ ≤ Real.exp S ∧ ‖(((τ i)⁻¹ : Fˣ) : F)‖ ≤ Real.exp S) →
      ∀ v, ‖d.torusZ τ v‖ ≤ Real.exp S * ‖v‖ := fun τ hτ v => by
    have hv : 0 ≤ Real.exp S * ‖v‖ := by positivity
    have hc : ∀ i, ‖(d.torusCoeff τ i : F)‖ ≤ Real.exp S := fun i => by
      unfold torusCoeff
      split_ifs
      · exact (hτ _).1
      · exact (hτ _).2
      · simpa using hE
    rw [torusZ_apply, Prod.norm_def]
    refine max_le ((norm_fst_le v).trans (le_mul_of_one_le_left (norm_nonneg _) hE))
      ((pi_norm_le_iff_of_nonneg hv).2 fun i => ?_)
    rw [norm_mul]
    exact mul_le_mul (hc i) ((norm_le_pi_norm v.2 i).trans (norm_snd_le v)) (norm_nonneg _)
      (Real.exp_pos _).le
  have hn : d.logNormSO (d.Pbar x) ≤ 1 + S := by
    rw [logNormSO, Pbar_mirabLift_fst, Pbar_mirabLift_diagonal_snd]
    refine add_le_add_right ((Real.log_le_iff_le_exp (lt_max_of_lt_left
      (one_pos.trans_le (one_le_glMaxNorm _)))).2 (max_le ?_ ?_)) _
    · exact glMaxNorm_le_of_bound _ hE
        (fun v => le_mul_of_one_le_left (norm_nonneg _) hE)
        fun v => by
          rw [OneMemClass.coe_one, inv_one]
          exact le_mul_of_one_le_left (norm_nonneg _) hE
    · refine glMaxNorm_le_of_bound _ hE (hb _ fun i => hexp _) fun v => ?_
      rw [show (d.torusZ (a ∘ Fin.rev))⁻¹ = d.torusZ (a ∘ Fin.rev)⁻¹ from d.torusZ_inv _]
      exact hb _ (fun i => ⟨(hexp _).2, by simpa using (hexp (Fin.rev i)).1⟩) v
  calc _ ≤ C * (1 + S) := h1.trans (mul_le_mul_of_nonneg_left hn hC)
    _ ≤ C * ((1 + κ⁻¹) * diagLogNorm a) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        have h3 := one_le_diagLogNorm a
        have h4 : 0 ≤ ∑ i, |Real.log (absF (a i : F))| := by positivity
        have h5 : 0 < κ⁻¹ := inv_pos.2 hκ
        rw [hS, diagLogNorm]
        nlinarith
    _ = _ := by ring

/-! ## 5. Convergence of one integral (BP (7.4.17)) -/

omit [IsUltrametricDist F] in
theorem continuous_mirabWeight : Continuous d.mirabWeight :=
  (Real.continuous_sqrt.comp (NNReal.continuous_coe.comp
    (TauCeti.continuous_modularCharacter.comp (d.continuous_auxLevi.comp
      (continuous_id.prodMk continuous_const))))).inv₀ fun _ =>
        (Real.sqrt_pos.2 (modularCharacterFun_pos _)).ne'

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

/-- **`Ξ^{H̃\G̃}(ak) σ(ak)^N δ(ak)^{-1/2} ≤ C δ_B(a)^{1/2} (1 + ∑ |log |a_i||)^M`** for `a`
diagonal and `k ∈ GL_r(𝒪)`. -/
theorem exists_xiHG_mirabLift_le {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) (N : ℕ) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a : Fin d.r → Fˣ, ∀ k ∈ integralGL F d.r,
      d.xiHG C₀ (d.mkHG (d.mirabLift (GeneralLinearGroup.diagonal a * k))) *
        d.logNormHG (d.mkHG (d.mirabLift (GeneralLinearGroup.diagonal a * k))) ^ N *
        d.mirabWeight (GeneralLinearGroup.diagonal a * k) ≤
      C * √(diagModulus a) * diagLogNorm a ^ M := by
  obtain ⟨n, l, b, hb, hf, h0⟩ := d.exists_isFrame_z00
  have hK := isCompact_integralGL F d.r
  have hK' := hK.image d.continuous_mirabLift
  obtain ⟨c₁, hc₁, h₁⟩ := d.prop_8_4_1_i_a C₀ hC₀ hC₀' hK'
  obtain ⟨IW₀⟩ := d.base.exists_iwasawaDatum
  obtain ⟨c₂, hc₂, h₂⟩ := prop_8_4_1_ii_a_upper hb hf h0 C₀ hC₀' IW₀
  obtain ⟨c₃, hc₃, h₃⟩ := d.exists_logNormHG_mul_le_add hK'
  obtain ⟨c₄, hc₄, h₄⟩ := d.exists_logNormHG_mirabLift_diagonal_le
  obtain ⟨c₅, h₅⟩ := hK.bddAbove_image d.continuous_mirabWeight.continuousOn
  have hc₅ : 0 ≤ c₅ := (d.mirabWeight_pos 1).le.trans (h₅ ⟨1, one_mem _, rfl⟩)
  have hX : 0 ≤ IW₀.xiHC 1 := IW₀.toIwasawaDecomp.xi_nonneg 1
  refine ⟨N, c₁ * (c₂ * IW₀.xiHC 1) * (c₄ + c₃) ^ N * c₅, by positivity, fun a k hk => ?_⟩
  set t := GeneralLinearGroup.diagonal a
  have ht : ((d.Pbar (d.mirabLift t)).2 : d.V ≃ₗ[F] d.V) = d.torusZ (a ∘ Fin.rev) :=
    d.Pbar_mirabLift_diagonal_snd a
  have hM : d.mirabLift t ∈ d.flagLeviZ.M := mem_flagLeviZ_of_torusZ ht
  have hkK : d.mirabLift k ∈ d.mirabLift '' (integralGL F d.r : Set (GL (Fin d.r) F)) :=
    ⟨k, hk, rfl⟩
  have hD := (d.mirabWeight_pos t).le
  have hL := one_le_diagLogNorm a
  have hδ := (diagModulus_pos a).le
  -- `Ξ(a) δ(a)^{-1/2} ≤ C δ_B(a)^{1/2}`
  have e₁ : d.xiHG C₀ (d.mkHG (d.mirabLift t)) * d.mirabWeight t ≤
      c₂ * IW₀.xiHC 1 * √(diagModulus a) := by
    have h := h₂ _ (d.mirabLift_diagonal_mem_cone hb hf a) ⟨_, hM⟩ 1 _
      (d.Pbar_mirabLift_fst t) ht (by rw [map_one, mul_one])
    have hp : 0 < ∏ i, absF (a i : F) ^ (d.m + d.r) :=
      Finset.prod_pos fun i _ => pow_pos (absF_pos (a i).ne_zero) _
    rw [d.modularCharacter_mirabLift_diagonal a hM, Real.sqrt_mul hδ] at h
    refine (mul_le_mul_of_nonneg_right h hD).trans_eq ?_
    rw [d.mirabWeight_diagonal a]
    field_simp
  have e₂ : d.logNormHG (d.mkHG (d.mirabLift t * d.mirabLift k)) ≤ (c₄ + c₃) * diagLogNorm a := by
    have := (h₃ (d.mirabLift t) _ hkK).1
    nlinarith [h₄ a]
  have e₃ := zero_le_one.trans (d.one_le_logNormHG (d.mkHG (d.mirabLift t * d.mirabLift k)))
  have e₄ : d.mirabWeight k ≤ c₅ := h₅ ⟨k, hk, rfl⟩
  have e₅ := (d.mirabWeight_pos k).le
  have e₆ := d.xiHG_nonneg C₀ (d.mkHG (d.mirabLift t))
  rw [map_mul, mirabWeight_mul]
  calc _ ≤ (c₁ * d.xiHG C₀ (d.mkHG (d.mirabLift t))) * ((c₄ + c₃) * diagLogNorm a) ^ N *
        (d.mirabWeight t * c₅) := by
        gcongr
        exact (h₁ _ _ hkK).1
    _ = c₁ * (d.xiHG C₀ (d.mkHG (d.mirabLift t)) * d.mirabWeight t) *
        ((c₄ + c₃) * diagLogNorm a) ^ N * c₅ := by ring
    _ ≤ c₁ * (c₂ * IW₀.xiHC 1 * √(diagModulus a)) * ((c₄ + c₃) * diagLogNorm a) ^ N * c₅ := by
        gcongr
    _ = _ := by rw [mul_pow]; ring

end Ultrametric

section PAdic

variable [PAdicField F]

/-- **`𝒫¹_{w,w'}(f) = ∫∫_{(N_r\GL_r)²} W(γ) conj W'(γ') 𝒫_{H̃,ξ̃}(f(γ⁻¹ · γ')) δ(γγ')^{-1/2} dγ' dγ`**
(Thesis, (9.3.13)-(9.3.19); Beuzart-Plessis, Astérisque 418, (7.4.12)-(7.4.18)). -/
def whittakerExpansion (d : GGPData F) [MeasurableSpace (GL (Fin d.r) F)]
    [BorelSpace (GL (Fin d.r) F)] (χ : CentralCharOn d) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) (m : Measure (CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype))
    (W W' : GL (Fin d.r) F → ℂ) (f : ↥d.G → ℂ) : ℂ :=
  ∫ q, ∫ q', W (CosetSpace.out _ q) * conj (W' (CosetSpace.out _ q')) *
    d.xiIntegral χ ψ IW (fun g =>
      f ((d.mirabLift (CosetSpace.out _ q))⁻¹ * g * d.mirabLift (CosetSpace.out _ q'))) *
    ((d.mirabWeight (CosetSpace.out _ q) * d.mirabWeight (CosetSpace.out _ q') : ℝ) : ℂ) ∂m ∂m

variable {d : GGPData F} [MeasurableSpace (GL (Fin d.r) F)] [BorelSpace (GL (Fin d.r) F)]

/-! ## 6. The double integral `𝒫¹`: measurability on `N_r\GL_r` -/

omit [MeasurableSpace (GL (Fin d.r) F)] [BorelSpace (GL (Fin d.r) F)] in
/-- `γ ↦ W_w(γ)` is locally constant on `GL_r`. -/
private theorem isLocallyConstant_whittakerFn {μ : UnitaryRep (GL (Fin (d.r + 1)) F)}
    (ℓ : Module.Dual ℂ ↥(smoothVectors μ)) (w : ↥(smoothVectors μ)) :
    IsLocallyConstant fun γ : GL (Fin d.r) F => whittakerFn ℓ w (leftCornerGL γ 0) := by
  obtain ⟨V, hV, hVe⟩ := (mem_smoothVectors_iff μ).1 w.property
  have hlc : IsLocallyConstant fun g => whittakerFn ℓ w g :=
    isLocallyConstant_of_mul_right_invariant hV fun x k hk => by
      rw [whittakerFn, smoothAction, map_mul, mul_apply_eq_comp]
      exact congrArg _ (congrArg _ (Subtype.ext (hVe k hk)))
  simpa only [Function.comp_def, leftCornerGL_zero] using
    hlc.comp_continuous (continuous_stabilizeGL (Nat.le_succ d.r))

omit [MeasurableSpace (GL (Fin d.r) F)] [BorelSpace (GL (Fin d.r) F)] in
/-- `W_w(uγ) = conj ξ̃(u) W_w(γ)` for `u ∈ N_r`. -/
private theorem whittakerFn_mirabLift_mul (ψ : NontrivialAddChar F)
    {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} {ℓ : Module.Dual ℂ ↥(smoothVectors μ)}
    (hℓ : ℓ ∈ whittakerForms (ψ.scale (-d.ν)) μ) (w : ↥(smoothVectors μ)) {u : GL (Fin d.r) F}
    (hu : u ∈ upperUnitriangularGroup (Fin d.r) F) (γ : GL (Fin d.r) F) :
    whittakerFn ℓ w (leftCornerGL (u * γ) 0) =
      conj (d.xi ψ.toAddChar ⟨d.mirabLift u, d.mirabLift_mem_H hu⟩) *
        whittakerFn ℓ w (leftCornerGL γ 0) := by
  rw [d.xi_mirabLift ψ hu (leftCornerGL_mem hu), Complex.conj_conj, whittakerFn,
    smoothAction_leftCornerGL_mul]
  exact hℓ ⟨_, leftCornerGL_mem hu⟩ _

omit [MeasurableSpace (GL (Fin d.r) F)] [BorelSpace (GL (Fin d.r) F)] in
theorem measurable_xiHG {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀) : Measurable (d.xiHG C₀) :=
  d.isInvariantQuotient_mkHG.measurable_of_relXi d.isQuotientMap_mkHG hC₀ (d.xiHG_mkHG C₀)

instance isClosed_range_subtype_unitriangular (n : ℕ) :
    IsClosed (((upperUnitriangularGroup (Fin n) F).subtype.range : Subgroup _) :
      Set (GL (Fin n) F)) := by
  rw [Subgroup.range_subtype]; exact isClosed_upperUnitriangularGroup _ _

section Whittaker

variable [MeasurableSpace (GL (Fin (d.r + 1)) F)] [BorelSpace (GL (Fin (d.r + 1)) F)]
  {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} (hμ : IsTempered μ) (ψ : NontrivialAddChar F)
  {ℓ : Module.Dual ℂ ↥(smoothVectors μ)} (hℓ : ℓ ∈ whittakerForms (ψ.scale (-d.ν)) μ)
  (μU : Measure ↥(upperUnitriangularGroup (Fin d.r) F)) [μU.IsHaarMeasure]
  {m : Measure (CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype)}
  (hm : IsWeilMeasure (upperUnitriangularGroup (Fin d.r) F).subtype haar μU m)
include hμ hℓ hm

/-- **`∫_{N_r\GL_r} |W_w(γ)| Ξ^{H̃\G̃}(γ) σ(γ)^N δ(γ)^{-1/2} dγ < ∞`** for every `N`
(Beuzart-Plessis, Astérisque 418, (7.4.17), p. 179; Thesis, proof of Prop. 9.3.7). -/
theorem lintegral_whittakerFn_mul_xiHG_lt_top {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) (N : ℕ) (w : ↥(smoothVectors μ)) :
    ∫⁻ q, ‖whittakerFn ℓ w (leftCornerGL (CosetSpace.out _ q) 0) *
      ((d.xiHG C₀ (d.mkHG (d.mirabLift (CosetSpace.out _ q))) *
        d.logNormHG (d.mkHG (d.mirabLift (CosetSpace.out _ q))) ^ N *
        d.mirabWeight (CosetSpace.out _ q) : ℝ) : ℂ)‖ₑ ∂m < ∞ := by
  obtain ⟨M, C, hC, h⟩ := d.exists_xiHG_mirabLift_le hC₀ hC₀' N
  refine lintegral_whittakerFn_mul_lt_top hμ hℓ μU hm (C := C) (N := M)
    (Θ := fun γ => d.xiHG C₀ (d.mkHG (d.mirabLift γ)) *
      d.logNormHG (d.mkHG (d.mirabLift γ)) ^ N * d.mirabWeight γ) (fun u hu γ => ?_)
    (fun a k hk => ?_) w
  · simp only [d.mkHG_mirabLift_mul hu, d.mirabWeight_mul_left hu]
  · refine (abs_of_nonneg ?_).trans_le (h a k hk)
    exact mul_nonneg (mul_nonneg (d.xiHG_nonneg _ _) (pow_nonneg (zero_le_one.trans
      (d.one_le_logNormHG _)) _)) (d.mirabWeight_pos _).le

/-- `|W_w| Ξ^{H̃\G̃} σ^N δ^{-1/2}` is integrable on `N_r\GL_r`. -/
private theorem integrable_whittakerFn_mul_xiHG {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) (N : ℕ) (w : ↥(smoothVectors μ)) :
    Integrable (fun q => ‖whittakerFn ℓ w (leftCornerGL (CosetSpace.out _ q) 0)‖ *
      (d.xiHG C₀ (d.mkHG (d.mirabLift (CosetSpace.out _ q))) *
        d.logNormHG (d.mkHG (d.mirabLift (CosetSpace.out _ q))) ^ N *
        d.mirabWeight (CosetSpace.out _ q))) m := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have hX : Measurable fun γ : GL (Fin d.r) F => d.mkHG (d.mirabLift γ) :=
    (d.isQuotientMap_mkHG.continuous.comp d.continuous_mirabLift).measurable
  have hM := CosetSpace.measurable_comp_out (upperUnitriangularGroup (Fin d.r) F).subtype
    (G := fun γ => ‖whittakerFn ℓ w (leftCornerGL γ 0)‖ * (d.xiHG C₀ (d.mkHG (d.mirabLift γ)) *
      d.logNormHG (d.mkHG (d.mirabLift γ)) ^ N * d.mirabWeight γ)) ?_ fun u γ => ?_
  · refine ⟨hM.aestronglyMeasurable, (lintegral_congr fun q => ?_).trans_lt
      (lintegral_whittakerFn_mul_xiHG_lt_top hμ ψ hℓ μU hm hC₀ hC₀' N w)⟩
    rw [← ofReal_norm, ← ofReal_norm]
    simp only [norm_mul, norm_norm, Complex.norm_real]
  · exact (isLocallyConstant_whittakerFn ℓ w).continuous.norm.measurable.mul
      ((((measurable_xiHG hC₀).comp hX).mul ((d.measurable_logNormHG.comp hX).pow_const N)).mul
        d.continuous_mirabWeight.measurable)
  · change ‖whittakerFn ℓ w (leftCornerGL (u * γ) 0)‖ * _ = _
    rw [whittakerFn_mirabLift_mul ψ hℓ w u.property, norm_mul, RCLike.norm_conj, d.norm_xi, one_mul,
      Subgroup.subtype_apply, d.mkHG_mirabLift_mul u.property, d.mirabWeight_mul_left u.property]

omit hμ hℓ [MeasurableSpace (GL (Fin (d.r + 1)) F)] [BorelSpace (GL (Fin (d.r + 1)) F)] in
private theorem sigmaFinite_of_isWeilMeasure : SigmaFinite m := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have := isMulRightInvariant_unitriangular μU
  have hU : IsClosed (upperUnitriangularGroup (Fin d.r) F : Set (GL (Fin d.r) F)) :=
    isClosed_upperUnitriangularGroup _ _
  have := hm.isFiniteMeasureOnCompacts continuous_subtypeVal hU.isClosedEmbedding_subtypeVal
  exact SigmaFinite.of_isFiniteMeasureOnCompacts _

/-- **Absolute convergence and continuity of `𝒫¹_{w,w'}` on `𝒞^w`**: an integrable bound, linear in
the seminorm `‖f‖_n` on the functions bi-invariant under `K'`. -/
theorem exists_whittakerExpansion_bound (χ : CentralCharOn d) (IW : d.IwasawaDatum)
    (w w' : ↥(smoothVectors μ)) (n : ℕ) {K' : Subgroup ↥d.G} (hK' : IsOpen (K' : Set ↥d.G)) :
    ∃ B : CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype ×
        CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype → ℝ,
      Integrable B (m.prod m) ∧ ∀ f ∈ d.WeakSchwartzChi χ IW, IsBiInvariant K' f →
        d.HasWeakGrowth IW n f → ∀ q q',
        ‖whittakerFn ℓ w (leftCornerGL (CosetSpace.out _ q) 0) *
          conj (whittakerFn ℓ w' (leftCornerGL (CosetSpace.out _ q') 0)) *
          d.xiIntegral χ ψ IW (fun g =>
            f ((d.mirabLift (CosetSpace.out _ q))⁻¹ * g * d.mirabLift (CosetSpace.out _ q'))) *
          ((d.mirabWeight (CosetSpace.out _ q) * d.mirabWeight (CosetSpace.out _ q') : ℝ) : ℂ)‖ ≤
        d.weakSeminorm IW n f * B (q, q') := by
  have := sigmaFinite_of_isWeilMeasure μU hm
  obtain ⟨C₀, hC₀, h1⟩ := exists_compact_mem_nhds (1 : ↥d.G)
  have hC₀' : (interior C₀).Nonempty := ⟨1, mem_interior_iff_mem_nhds.2 h1⟩
  obtain ⟨N, h⟩ := exists_norm_xiIntegral_translate_le hC₀ hC₀' χ ψ IW n
  obtain ⟨C, hC, h⟩ := h K' hK'
  refine ⟨_, ((integrable_whittakerFn_mul_xiHG hμ ψ hℓ μU hm hC₀ hC₀' N w).mul_prod
    (integrable_whittakerFn_mul_xiHG hμ ψ hℓ μU hm hC₀ hC₀' N w')).const_mul C,
    fun f hf hfK hn q q' => ?_⟩
  have hb := h f hf hfK hn (d.mirabLift (CosetSpace.out _ q')) (d.mirabLift (CosetSpace.out _ q))
  have h2 := (d.mirabWeight_pos (CosetSpace.out _ q)).le
  have h3 := (d.mirabWeight_pos (CosetSpace.out _ q')).le
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg h2 h3)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_nonneg h2 h3)).trans_eq ?_
  ring

end Whittaker

end PAdic

end GGPData

end GSpinGGP
