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

/-- **The double integral `𝒫¹_{w,w'}(f)`**, equal to
`∫∫_{(N_r\GL_r)²} W(γ) conj W'(γ') 𝒫_{H̃,ξ̃}(f(γ⁻¹ · γ')) δ(γγ')^{-1/2} dγ' dγ` (Thesis,
(9.3.13)-(9.3.19); Beuzart-Plessis, Astérisque 418, (7.4.12)-(7.4.18)). -/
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
/-- `W_w` is locally constant on `GL_{r+1}`. -/
private theorem isLocallyConstant_whittakerFn {μ : UnitaryRep (GL (Fin (d.r + 1)) F)}
    (ℓ : Module.Dual ℂ ↥(smoothVectors μ)) (w : ↥(smoothVectors μ)) :
    IsLocallyConstant (whittakerFn ℓ w) := by
  obtain ⟨V, hV, hVe⟩ := (mem_smoothVectors_iff μ).1 w.property
  refine isLocallyConstant_of_mul_right_invariant hV fun x k hk => ?_
  rw [whittakerFn, smoothAction, map_mul, mul_apply_eq_comp]
  exact congrArg _ (congrArg _ (Subtype.ext (hVe k hk)))

omit [MeasurableSpace (GL (Fin d.r) F)] [BorelSpace (GL (Fin d.r) F)] in
/-- `γ ↦ W_w(γ)` is continuous on `GL_r`. -/
private theorem continuous_whittakerFn_leftCornerGL {μ : UnitaryRep (GL (Fin (d.r + 1)) F)}
    (ℓ : Module.Dual ℂ ↥(smoothVectors μ)) (w : ↥(smoothVectors μ)) :
    Continuous fun γ : GL (Fin d.r) F => whittakerFn ℓ w (leftCornerGL γ 0) := by
  simpa only [Function.comp_def, leftCornerGL_zero] using
    (isLocallyConstant_whittakerFn ℓ w).continuous.comp (continuous_stabilizeGL (Nat.le_succ d.r))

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
  · exact (continuous_whittakerFn_leftCornerGL ℓ w).norm.measurable.mul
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

/-! ## 7. Compact support: a bound for the integral over `H` -/

section Translates

variable [PAdicField F] {d : GGPData F} {χ : CentralCharOn d}

/-- `∫_{H/A_{G,H}} |f(x⁻¹ h y)| dh ≤ C Ξ^{H\G}(x) σ(x)^N Ξ^{H\G}(y) σ(y)^N` for `f` locally constant
and compactly supported modulo `A_G` (Beuzart-Plessis, Astérisque 418, proof of (7.4.16),
pp. 177-178).  If the integrand does not vanish then `y ∈ H x A_G Ω` with `Ω` compact, and the
integral is at most that of `Ξ σ^{-D}` over `y⁻¹ H y`, which is Thesis Prop. 8.4.1(v). -/
theorem exists_lintegral_translate_le (IW : d.IwasawaDatum) {C₀ : Set ↥d.G} (hC₀ : IsCompact C₀)
    (hC₀' : (interior C₀).Nonempty) {f : ↥d.G → ℂ} (hf : IsLocallyConstant f)
    (hχ : IsChiEquivariant d χ f) (hfc : HasCompactSupportModAG d f) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x y : ↥d.G,
      ∫⁻ q : d.HmodAGH, ‖f (x⁻¹ * (Quotient.out q : ↥d.H) * y)‖ₑ ∂haar ≤
        ENNReal.ofReal (C * (d.xiHG C₀ (d.mkHG x) * d.logNormHG (d.mkHG x) ^ N) *
          (d.xiHG C₀ (d.mkHG y) * d.logNormHG (d.mkHG y) ^ N)) := by
  have := d.isMulRightInvariant_haar_G
  obtain ⟨Ω, hΩ, hsupp⟩ := hfc
  obtain ⟨D, C₁, d', hC₁, hd', h₁⟩ := d.prop_8_4_1_v C₀ hC₀ hC₀' IW
  obtain ⟨c, hc, h₂⟩ := d.prop_8_4_1_i_a C₀ hC₀ hC₀' hΩ
  have hs := d.isLogNorm_logNormModAG
  -- `|f(ω g)| ≤ C₂ Ξ(g) σ(g)^{-D}`, uniformly in `ω ∈ Ω`
  obtain ⟨C₂, hC₂, h₃⟩ : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ ω ∈ Ω, ∀ g, ‖f (ω * g)‖ ≤
      C₂ * (IW.xiHC g * (d.logNormModAG g ^ D)⁻¹) := by
    obtain ⟨-, -, hB⟩ := (d.mem_HCSchwartzChi_iff χ).1
      (d.mem_HCSchwartzChi_of_hasCompactSupportModAG χ IW hf hχ ⟨Ω, hΩ, hsupp⟩)
    obtain ⟨B, hB⟩ := hB D
    obtain ⟨c₁, hc₁, hΞ⟩ := IW.toIwasawaDecomp.exists_xi_mul_mul_le hΩ
      (isCompact_singleton (x := 1))
    obtain ⟨c₂, hc₂, hσ⟩ := hs.exists_mul_mul_le_mul (hΩ.inv.union (isCompact_singleton (x := 1)))
    have hB0 : 0 ≤ B := le_trans (mul_nonneg (mul_nonneg (norm_nonneg _)
      (inv_nonneg.2 (IW.toIwasawaDecomp.xi_nonneg _))) (pow_nonneg (hs.nonneg _) _)) (hB ⟨1, rfl⟩)
    refine ⟨B * c₁ * c₂ ^ D, by positivity, fun ω hω g => ?_⟩
    have hp : 0 < IW.xiHC (ω * g) := IW.toIwasawaDecomp.xi_pos _
    have hq : 0 < d.logNormModAG (ω * g) := hs.pos _
    have hr : 0 < d.logNormModAG g := hs.pos _
    have e1 : ‖f (ω * g)‖ ≤ B * (IW.xiHC (ω * g) * (d.logNormModAG (ω * g) ^ D)⁻¹) := by
      have h := hB ⟨ω * g, rfl⟩
      simp only at h
      rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ hp] at h
      rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hq D)]
      exact h
    have e2 : IW.xiHC (ω * g) ≤ c₁ * IW.xiHC g := by
      have h := hΞ g ω hω 1 rfl
      rwa [mul_one] at h
    have e0 : 0 ≤ IW.xiHC g := IW.toIwasawaDecomp.xi_nonneg g
    have e3 : (d.logNormModAG (ω * g) ^ D)⁻¹ ≤ c₂ ^ D * (d.logNormModAG g ^ D)⁻¹ := by
      have h := hσ (ω * g) ω⁻¹ (Or.inl (Set.inv_mem_inv.2 hω)) 1 (Or.inr rfl)
      rw [inv_mul_cancel_left, mul_one] at h
      rw [inv_le_comm₀ (pow_pos hq D) (by positivity), mul_inv, inv_inv, ← div_eq_inv_mul,
        div_le_iff₀ (by positivity), ← mul_pow, mul_comm]
      exact pow_le_pow_left₀ hr.le h D
    calc _ ≤ B * (IW.xiHC (ω * g) * (d.logNormModAG (ω * g) ^ D)⁻¹) := e1
      _ ≤ B * (c₁ * IW.xiHC g * (c₂ ^ D * (d.logNormModAG g ^ D)⁻¹)) := by
        gcongr
      _ = _ := by ring
  have hX := d.xiHG_nonneg C₀
  have hL := d.one_le_logNormHG
  refine ⟨⌈d'⌉₊, C₂ * C₁ * c, by positivity, fun x y => ?_⟩
  by_cases h0 : ∀ h : ↥d.H, f (x⁻¹ * h * y) = 0
  · simp only [h0]; simp
  push Not at h0
  obtain ⟨h₀, h0⟩ := h0
  obtain ⟨a, ha, ω, hω, hx⟩ := Set.mem_mul.1 (hsupp (Function.mem_support.2 h0))
  have hac : ∀ g, g * a = a * g := Subgroup.mem_center_iff.1 (d.AG_le_center ha)
  -- translate the variable by `h₀`
  have hinv : ∀ (u : ↥d.H), ∀ z ∈ d.AGH.subgroupOf d.H,
      ‖f (x⁻¹ * (u * z : ↥d.H) * y)‖ₑ = ‖f (x⁻¹ * (u : ↥d.G) * y)‖ₑ := fun u z hz => by
    rw [show u * z = z * u from
      Subtype.ext (Subgroup.mem_center_iff.1 (d.AG_le_center (d.AGH_le_AG hz)) u)]
    refine invariant_AGHinH (φ := fun g => ‖f g‖ₑ) (fun b hb g => ?_) _ _ z hz u
    change ‖f (((⟨b, hb⟩ : ↥d.AG) : ↥d.G) * g)‖ₑ = _
    rw [hχ, ← ofReal_norm, norm_mul, Circle.norm_coe, one_mul, ofReal_norm]
  have hpt : ∀ u : ↥d.H, ‖f (x⁻¹ * (h₀ * u : ↥d.H) * y)‖ₑ ≤
      ENNReal.ofReal (C₂ * (IW.xiHC (y⁻¹ * u * y) * (d.logNormModAG (y⁻¹ * u * y) ^ D)⁻¹)) :=
    fun u => by
      have e : x⁻¹ * (h₀ * u : ↥d.H) * y = ((⟨a, ha⟩ : ↥d.AG) : ↥d.G) * (ω * (y⁻¹ * u * y)) := by
        rw [Subgroup.coe_mul, ← mul_assoc a ω, hx]; group
      rw [e, hχ, ← ofReal_norm, norm_mul, Circle.norm_coe, one_mul]
      exact ENNReal.ofReal_le_ofReal (h₃ ω hω _)
  have hy : d.mkHG y = d.mkHG (x * ω) := by
    refine ((d.mkHG_eq_mkHG_iff _ _).2 ⟨(h₀ : ↥d.G), h₀.property, a⁻¹, inv_mem ha, ?_⟩)
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← Subgroup.mem_center_iff.1 (d.AG_le_center ha) ω |>.symm,
      hx]
    group
  obtain ⟨hi, hle⟩ := h₁ y
  calc _ = ∫⁻ q : d.HmodAGH, ‖f (x⁻¹ * (h₀ * Quotient.out q : ↥d.H) * y)‖ₑ ∂haar :=
        (lintegral_out_mul_left_of_invariant (haar : Measure d.HmodAGH)
          (f := fun u : ↥d.H => ‖f (x⁻¹ * (u : ↥d.G) * y)‖ₑ) hinv h₀).symm
    _ ≤ ∫⁻ q : d.HmodAGH, ENNReal.ofReal (C₂ * (IW.xiHC (y⁻¹ * (Quotient.out q : ↥d.H) * y) *
          (d.logNormModAG (y⁻¹ * (Quotient.out q : ↥d.H) * y) ^ D)⁻¹)) ∂haar :=
        lintegral_mono fun q => hpt _
    _ = ENNReal.ofReal (C₂ * ∫ q : d.HmodAGH, IW.xiHC (y⁻¹ * (Quotient.out q : ↥d.H) * y) *
          (d.logNormModAG (y⁻¹ * (Quotient.out q : ↥d.H) * y) ^ D)⁻¹ ∂haar) := by
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul C₂)
          (.of_forall fun q => mul_nonneg hC₂ (mul_nonneg (IW.toIwasawaDecomp.xi_nonneg _)
            (inv_nonneg.2 (pow_nonneg (hs.nonneg _) _))))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ?_
  have e1 : d.xiHG C₀ (d.mkHG y) ≤ c * d.xiHG C₀ (d.mkHG x) := hy ▸ (h₂ x ω hω).1
  have e2 : d.logNormHG (d.mkHG y) ^ d' ≤ d.logNormHG (d.mkHG y) ^ ⌈d'⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (hL _) (Nat.le_ceil _)
  have e3 : 1 ≤ d.logNormHG (d.mkHG x) ^ ⌈d'⌉₊ := one_le_pow₀ (hL _)
  have e4 := hX (d.mkHG x)
  have e5 := hX (d.mkHG y)
  have e6 : 0 ≤ d.logNormHG (d.mkHG y) := zero_le_one.trans (hL _)
  calc _ ≤ C₂ * (C₁ * d.xiHG C₀ (d.mkHG y) ^ 2 * d.logNormHG (d.mkHG y) ^ d') := by gcongr
    _ ≤ C₂ * (C₁ * ((c * d.xiHG C₀ (d.mkHG x)) * d.xiHG C₀ (d.mkHG y)) *
        (d.logNormHG (d.mkHG y) ^ ⌈d'⌉₊ * d.logNormHG (d.mkHG x) ^ ⌈d'⌉₊)) := by
      rw [sq]
      gcongr
      exact e2.trans (le_mul_of_one_le_right (pow_nonneg e6 _) e3)
    _ = _ := by ring

/-- A translate `f(x⁻¹ · y)` of a function in `𝒞^w` of compact support modulo `A_G` is in `𝒞`. -/
private theorem translate_mem_HCSchwartzChi_of_hasCompactSupportModAG {IW : d.IwasawaDatum}
    {f : ↥d.G → ℂ} (hf : f ∈ d.WeakSchwartzChi χ IW) (hfc : HasCompactSupportModAG d f)
    (x y : ↥d.G) : (fun g => f (x⁻¹ * g * y)) ∈ d.HCSchwartzChi χ IW := by
  obtain ⟨⟨K', hK'o, -, hfK⟩, hχ, -⟩ :=
    mem_weakSchwartzChi_iff.1 (translate_mem_weakSchwartzChi hf x y)
  obtain ⟨Ω, hΩ, hs⟩ := hfc
  refine d.mem_HCSchwartzChi_of_hasCompactSupportModAG χ IW
    (isLocallyConstant_of_mul_right_invariant hK'o fun g k hk => (hfK k hk g).2) hχ
    ⟨(fun ω => x * ω * y⁻¹) '' Ω, hΩ.image (by fun_prop), fun g hg => ?_⟩
  obtain ⟨a, ha, ω, hω, h⟩ := Set.mem_mul.1 (hs hg)
  refine Set.mem_mul.2 ⟨a, ha, _, ⟨ω, hω, rfl⟩, ?_⟩
  have hc := Subgroup.mem_center_iff.1 (d.AG_le_center ha) x
  simp only
  rw [← mul_assoc, ← mul_assoc, ← hc, mul_assoc x, h]
  group

end Translates

/-! ## 8. The groups `H_Q̄/F^×` and `H̃/A_{G̃,H̃}` -/

section Groups

variable [LocalField F] (d : GGPData F)

/-- `p : H̃/A_{G̃,H̃} → N_{Z'}`, the unitriangular group of `GL(Z')`. -/
private def auxBarUnip : ↥d.auxBarH →* ↥(upperUnitriangularGroup (Fin (d.r + 1)) F) :=
  (((glMirabolic d.r F).subtype.comp d.auxBarMirabolic).comp d.auxBarH.subtype).codRestrict _
    fun s => (mem_upperUnitriangularGroup_iff_corner (d.auxBarMirabolic s)).2 (by
      have h := s.property
      rwa [Subgroup.mem_comap, auxBarProj_eq_comp] at h)

/-- `ξ̃` on `H̃/A_{G̃,H̃} ⊂ H_Q̄/F^×` (`auxBarXi_symm`). -/
private def auxBarXi (ψ : NontrivialAddChar F) : ↥d.auxBarH →* Circle :=
  ((glWhittakerChar (ψ.scale (-d.ν)) d.r).comp d.auxBarUnip)⁻¹

private theorem conj_auxBarXi (ψ : NontrivialAddChar F) (s : ↥d.auxBarH) :
    conj (d.auxBarXi ψ s : ℂ) = glWhittakerChar (ψ.scale (-d.ν)) d.r (d.auxBarUnip s) := by
  rw [← Circle.coe_inv_eq_conj]
  exact congrArg _ (inv_inv _)

/-- The lift `GL_r → H_Q̄/F^×`. -/
private def auxBarLevi : GL (Fin d.r) F →* ↥d.auxStab ⧸ d.auxCent :=
  (QuotientGroup.mk' d.auxCent).comp (d.auxLevi.comp (MonoidHom.inl _ _))

private theorem auxBarProj_auxBarLevi (γ : GL (Fin d.r) F) :
    d.auxBarProj (d.auxBarLevi γ) = γ :=
  congrArg Prod.fst (d.auxLeviProj_auxLevi (γ, 1))

private theorem auxBarMirabolic_auxBarLevi (γ : GL (Fin d.r) F) :
    (d.auxBarMirabolic (d.auxBarLevi γ) : GL (Fin (d.r + 1)) F) = leftCornerGL γ 0 :=
  congrArg Prod.fst (d.auxProj_auxLevi γ 1)

private theorem rpow_modularCharacter_auxBarLevi (γ : GL (Fin d.r) F) :
    (modularCharacter (d.auxBarLevi γ) : ℝ) ^ (-(1 / 2) : ℝ) = d.mirabWeight γ := by
  rw [modularCharacter_auxBar, auxBarProj_auxBarLevi, mirabWeight_eq, Real.sqrt_eq_rpow,
    Real.rpow_neg (pow_nonneg (absF_nonneg _) _)]

end Groups

section Integrand

variable [PAdicField F] {d : GGPData F}

/-- `f ∘ auxToG` on `H_Q̄/F^×`, for `f` equivariant under `A_G̃` with `χ` trivial on
`A_{G̃,H̃}`. -/
private theorem apply_auxToG_out {χ : CentralCharOn d} {f : ↥d.G → ℂ} (hχ : IsChiEquivariant d χ f)
    (y : ↥d.auxStab) :
    f (d.auxToG (Quotient.out (QuotientGroup.mk y : ↥d.auxStab ⧸ d.auxCent))) =
      f (d.auxToG y) := by
  refine comp_out_mk_of_invariant d.auxCent (f := fun y => f (d.auxToG y)) (fun g n hn => ?_) y
  have hn' := d.auxToG_mem_AGH_iff.2 hn
  have hc := Subgroup.mem_center_iff.1 (d.AGH_le_center hn') (d.auxToG g)
  change f (d.auxToG (g * n)) = _
  rw [map_mul, hc]
  have h := hχ ⟨d.auxToG n, d.AGH_le_AG hn'⟩ (d.auxToG g)
  rw [χ.trivial_AGH _ hn', inv_one, Circle.coe_one, one_mul] at h
  exact h

/-- `e : H_Q̄ ∩ H̃ / F^× ≅ H̃/A_{G̃,H̃}` is the isomorphism induced by `auxToG`. -/
private def IsAuxBarHEquiv (d : GGPData F) (e : ↥d.auxBarH ≃ₜ* d.HmodAGH) : Prop :=
  ∀ (y : ↥d.auxStab) (hy : QuotientGroup.mk y ∈ d.auxBarH) (h : ↥d.H),
    (h : ↥d.G) = d.pair ((d.auxProj y).2, (y : GSpin d.QV)) →
      e ⟨QuotientGroup.mk y, hy⟩ = QuotientGroup.mk h

private theorem exists_isAuxBarHEquiv (d : GGPData F) :
    ∃ e : ↥d.auxBarH ≃ₜ* d.HmodAGH, d.IsAuxBarHEquiv e :=
  d.exists_auxBarH_equiv

/-- **The isomorphism `H̃/A_{G̃,H̃} ≅ H_Q̄ ∩ H̃ / F^×` on the integrand**: it carries `ξ̃` to
`auxBarXi`, and `φ(ȳ⁻¹ s ȳ')` to `f(y⁻¹ h y')` for the function `φ = f ∘ auxToG`. -/
private theorem auxBarXi_symm (ψ : NontrivialAddChar F) {e : ↥d.auxBarH ≃ₜ* d.HmodAGH}
    (he : d.IsAuxBarHEquiv e) (q : d.HmodAGH) :
    (d.auxBarXi ψ (e.symm q) : ℂ) = d.xi ψ.toAddChar (Quotient.out q) ∧
      ∀ {χ : CentralCharOn d} {f : ↥d.G → ℂ}, IsChiEquivariant d χ f → ∀ y y' : ↥d.auxStab,
        f (d.auxToG (Quotient.out ((QuotientGroup.mk y : ↥d.auxStab ⧸ d.auxCent)⁻¹ *
          (e.symm q : ↥d.auxStab ⧸ d.auxCent) * QuotientGroup.mk y'))) =
          f ((d.auxToG y)⁻¹ * (Quotient.out q : ↥d.H) * d.auxToG y') := by
  obtain ⟨y₀, hy₀, hh⟩ : ((Quotient.out q : ↥d.H) : ↥d.G) ∈ d.auxH.map d.auxToG :=
    d.map_auxToG_auxH.symm ▸ (Quotient.out q : ↥d.H).property
  have hm : (QuotientGroup.mk y₀ : ↥d.auxStab ⧸ d.auxCent) ∈ d.auxBarH := d.mk_mem_auxBarH_iff.2 hy₀
  have hs : e.symm q = ⟨QuotientGroup.mk y₀, hm⟩ := by
    rw [ContinuousMulEquiv.symm_apply_eq, he y₀ hm (Quotient.out q) hh.symm]
    exact (Quotient.out_eq q).symm
  refine ⟨?_, fun {χ f} hχ y y' => ?_⟩
  · have h1 : d.xi ψ.toAddChar (Quotient.out q) = d.xi ψ.toAddChar ⟨d.auxToG y₀, hh ▸
        (Quotient.out q : ↥d.H).property⟩ := congrArg _ (Subtype.ext hh.symm)
    rw [hs, h1, d.xi_auxToG ψ hy₀, ← Complex.conj_conj (d.auxBarXi ψ _ : ℂ), conj_auxBarXi]
    rfl
  · rw [hs]
    refine (apply_auxToG_out hχ (y⁻¹ * y₀ * y')).trans ?_
    rw [map_mul, map_mul, map_inv, hh]

end Integrand

/-! ## 9. Transport of the double integral -/

section Transport

variable [LocalField F] {d : GGPData F}
  {m : Measure (CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype)}
  {ē : CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype ≃ₜ CosetSpace d.auxBarH.subtype}
  (hē : ∀ y, ē (CosetSpace.mk _ (d.auxBarProj y)) = CosetSpace.mk _ y) (c : ℝ≥0∞)
include hē

private theorem apply_out_transport {E : Type*} {K : ↥d.auxStab ⧸ d.auxCent → E}
    (hK : ∀ (s : ↥d.auxBarH) x, K (s * x) = K x)
    (q : CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype) :
    K (CosetSpace.out _ (ē q)) = K (d.auxBarLevi (CosetSpace.out _ q)) := by
  have h : ē q = CosetSpace.mk _ (d.auxBarLevi (CosetSpace.out _ q)) := by
    rw [← hē, auxBarProj_auxBarLevi, CosetSpace.mk_out]
  rw [h]
  exact CosetSpace.apply_out_mk d.auxBarH.subtype (Φ := K) hK _

private theorem integral_transport {K : ↥d.auxStab ⧸ d.auxCent → ℂ}
    (hK : ∀ (s : ↥d.auxBarH) x, K (s * x) = K x) :
    ∫ q, K (CosetSpace.out _ q) ∂(c • m.map ē) =
      (c.toReal : ℂ) * ∫ q, K (d.auxBarLevi (CosetSpace.out _ q)) ∂m := by
  rw [integral_smul_measure, ē.measurableEmbedding.integral_map, Complex.real_smul]
  congr 1
  exact integral_congr_ae (.of_forall fun q => apply_out_transport hē hK q)

private theorem lintegral_transport {K : ↥d.auxStab ⧸ d.auxCent → ℝ≥0∞}
    (hK : ∀ (s : ↥d.auxBarH) x, K (s * x) = K x) :
    ∫⁻ q, K (CosetSpace.out _ q) ∂(c • m.map ē) =
      c * ∫⁻ q, K (d.auxBarLevi (CosetSpace.out _ q)) ∂m := by
  rw [lintegral_smul_measure, ē.measurableEmbedding.lintegral_map, smul_eq_mul]
  congr 1
  exact lintegral_congr fun q => apply_out_transport hē hK q

end Transport

/-! ## 10. The functions on `H_Q̄/F^×` -/

section Twist

variable {D : Type*} [Group D] {S : Subgroup D} (ζ : ↥S →* Circle)

private theorem inv_mul_mul_mul (s t : ↥S) (x x' : D) :
    ((s : D) * x)⁻¹ * t * x' = x⁻¹ * (s⁻¹ * t : ↥S) * x' := by
  rw [Subgroup.coe_mul, Subgroup.coe_inv]; group

private theorem mul_mul_mul_mul (s t : ↥S) (x x' : D) :
    x⁻¹ * t * ((s : D) * x') = x⁻¹ * (t * s : ↥S) * x' := by
  rw [Subgroup.coe_mul]; group

private theorem conj_mul_self (s : ↥S) : conj (ζ s : ℂ) * ζ s = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

variable [MeasurableSpace ↥S] [MeasurableMul ↥S] (μS : Measure ↥S)

/-- `∫_S φ(x⁻¹ s x') ζ(s) ds` is `ζ`-equivariant in `x`. -/
private theorem integral_twist_mul_left [μS.IsMulLeftInvariant] (φ : D → ℂ) (s : ↥S) (x x' : D) :
    ∫ t : ↥S, φ (((s : D) * x)⁻¹ * t * x') * (ζ t : ℂ) ∂μS =
      ζ s * ∫ t : ↥S, φ (x⁻¹ * t * x') * (ζ t : ℂ) ∂μS := by
  rw [← integral_const_mul,
    ← integral_mul_left_eq_self (fun t : ↥S => (ζ s : ℂ) * (φ (x⁻¹ * t * x') * (ζ t : ℂ))) s⁻¹]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [inv_mul_mul_mul]
  rw [show (ζ t : ℂ) = ζ s * ζ (s⁻¹ * t) by rw [← Circle.coe_mul, ← map_mul, mul_inv_cancel_left]]
  ring

/-- `∫_S φ(x⁻¹ s x') ζ(s) ds` is `conj ζ`-equivariant in `x'`. -/
private theorem integral_twist_mul_right [μS.IsMulRightInvariant] (φ : D → ℂ) (s : ↥S) (x x' : D) :
    ∫ t : ↥S, φ (x⁻¹ * t * ((s : D) * x')) * (ζ t : ℂ) ∂μS =
      conj (ζ s : ℂ) * ∫ t : ↥S, φ (x⁻¹ * t * x') * (ζ t : ℂ) ∂μS := by
  rw [← integral_const_mul, ← integral_mul_right_eq_self
    (fun t : ↥S => conj (ζ s : ℂ) * (φ (x⁻¹ * t * x') * (ζ t : ℂ))) s]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [mul_mul_mul_mul]
  rw [map_mul, Circle.coe_mul, show conj (ζ s : ℂ) * (φ (x⁻¹ * (t * s : ↥S) * x') * (ζ t * ζ s)) =
    conj (ζ s : ℂ) * ζ s * (φ (x⁻¹ * (t * s : ↥S) * x') * ζ t) by ring, conj_mul_self, one_mul]

/-- `integral_mul_coefficient_eq` with the integrals over `S\D` transported by `λ : Q → D` to a
space `Q` with a measure `m`. -/
private theorem integral_mul_coefficient_eq_of_transport [TopologicalSpace D]
    [IsTopologicalGroup D] [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D]
    [BorelSpace D] [T2Space D] [BorelSpace ↥S] (hS : IsClosed (S : Set D)) (μD : Measure D)
    [μD.IsHaarMeasure] [μS.IsHaarMeasure] [μS.IsMulRightInvariant] (hδ : ∀ s : ↥S, modularCharacter (s : D) = 1)
    {ν : Measure (CosetSpace S.subtype)} [SFinite ν]
    (hν : IsWeilMeasure S.subtype (μD.withDensity fun y => (modularCharacter y : ℝ≥0∞)) μS ν)
    {Q : Type*} [MeasurableSpace Q] {m : Measure Q} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞)
    {l : Q → D}
    (hl : ∀ {K : D → ℂ}, (∀ (s : ↥S) x, K (s * x) = K x) →
      ∫ q, K (CosetSpace.out S.subtype q) ∂ν = (c.toReal : ℂ) * ∫ q, K (l q) ∂m)
    (hl' : ∀ {K : D → ℝ≥0∞}, (∀ (s : ↥S) x, K (s * x) = K x) →
      ∫⁻ q, K (CosetSpace.out S.subtype q) ∂ν = c * ∫⁻ q, K (l q) ∂m)
    {W W' φ : D → ℂ} (hW : ∀ (s : ↥S) x, W (s * x) = conj (ζ s : ℂ) * W x)
    (hW' : ∀ (s : ↥S) x, W' (s * x) = conj (ζ s : ℂ) * W' x)
    (hWm : Measurable W) (hWm' : Measurable W') (hφ : Measurable φ)
    (hfin : ∫⁻ q, ∫⁻ q', ‖W (l q)‖ₑ * ‖W' (l q')‖ₑ *
      (∫⁻ s : ↥S, ‖φ ((l q)⁻¹ * s * l q')‖ₑ ∂μS) *
      ENNReal.ofReal ((modularCharacter (l q) : ℝ) ^ (-(1 / 2) : ℝ) *
        (modularCharacter (l q') : ℝ) ^ (-(1 / 2) : ℝ)) ∂m ∂m < ∞) :
    ∫ y, φ y * (∫ q, W (l q) * conj (W' (l q * y)) ∂m) *
        (((modularCharacter y : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ∂μD =
      c.toReal * ∫ q, ∫ q', W (l q) * conj (W' (l q')) *
        (∫ s : ↥S, φ ((l q)⁻¹ * s * l q') * (ζ s : ℂ) ∂μS) *
        (((modularCharacter (l q) : ℝ) ^ (-(1 / 2) : ℝ) *
          (modularCharacter (l q') : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) ∂m ∂m := by
  have hδ' : ∀ (s : ↥S) x, modularCharacter ((s : D) * x) = modularCharacter x := fun s x => by
    rw [map_mul, hδ, one_mul]
  have hWe : ∀ {W : D → ℂ}, (∀ (s : ↥S) x, W (s * x) = conj (ζ s : ℂ) * W x) →
      ∀ (s : ↥S) x, ‖W (s * x)‖ₑ = ‖W x‖ₑ := fun hW s x => by
    rw [← ofReal_norm, ← ofReal_norm, hW, norm_mul, RCLike.norm_conj, Circle.norm_coe, one_mul]
  have hc' : (c.toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos hc0 hc).ne'
  -- absolute convergence over `(S\D)²`
  let L : D → D → ℝ≥0∞ := fun x x' => ‖W x‖ₑ * ‖W' x'‖ₑ *
    (∫⁻ s : ↥S, ‖φ (x⁻¹ * s * x')‖ₑ ∂μS) * ENNReal.ofReal
      ((modularCharacter x : ℝ) ^ (-(1 / 2) : ℝ) * (modularCharacter x' : ℝ) ^ (-(1 / 2) : ℝ))
  have hL : ∀ (s : ↥S) x x', L (s * x) x' = L x x' := fun s x x' => by
    simp only [L, hWe hW, hδ', inv_mul_mul_mul]
    rw [lintegral_mul_left_eq_self (fun t : ↥S => ‖φ (x⁻¹ * t * x')‖ₑ)]
  have hL' : ∀ (s : ↥S) x x', L x (s * x') = L x x' := fun s x x' => by
    simp only [L, hWe hW', hδ', mul_mul_mul_mul]
    rw [lintegral_mul_right_eq_self (fun t : ↥S => ‖φ (x⁻¹ * t * x')‖ₑ)]
  have hfin' : ∫⁻ q, ∫⁻ q', L (CosetSpace.out S.subtype q) (CosetSpace.out S.subtype q') ∂ν ∂ν
      < ∞ := by
    simp only [fun x => hl' (K := L x) (hL' · x)]
    rw [lintegral_const_mul' _ _ hc, hl' (K := fun x => ∫⁻ q', L x (l q') ∂m) fun s x => by
      simp only [hL]]
    exact ENNReal.mul_lt_top hc.lt_top (ENNReal.mul_lt_top hc.lt_top hfin)
  have key := integral_mul_coefficient_eq hS μD μS hδ hν ζ hW hW' hWm hWm' hφ hfin'
  -- the right-hand side
  let R : D → D → ℂ := fun x x' => W x * conj (W' x') *
    (∫ s : ↥S, φ (x⁻¹ * s * x') * (ζ s : ℂ) ∂μS) * (((modularCharacter x : ℝ) ^ (-(1 / 2) : ℝ) *
      (modularCharacter x' : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)
  have hR : ∀ (s : ↥S) x x', R (s * x) x' = R x x' := fun s x x' => by
    simp only [R]
    rw [hW, integral_twist_mul_left, hδ']
    linear_combination R x x' * conj_mul_self ζ s
  have hR' : ∀ (s : ↥S) x x', R x (s * x') = R x x' := fun s x x' => by
    simp only [R]
    rw [hW', integral_twist_mul_right, hδ', map_mul, Complex.conj_conj]
    linear_combination R x x' * conj_mul_self ζ s
  have h1 : ∫ q, ∫ q', R (CosetSpace.out S.subtype q) (CosetSpace.out S.subtype q') ∂ν ∂ν =
      c.toReal * (c.toReal * ∫ q, ∫ q', R (l q) (l q') ∂m ∂m) := by
    simp only [fun x => hl (K := R x) (hR' · x)]
    rw [integral_const_mul, hl (K := fun x => ∫ q', R x (l q') ∂m) fun s x => by simp only [hR]]
  -- the left-hand side
  have h2 : ∀ y, ∫ q, W (CosetSpace.out S.subtype q) * conj (W' (CosetSpace.out S.subtype q * y))
      ∂ν = c.toReal * ∫ q, W (l q) * conj (W' (l q * y)) ∂m := fun y =>
    hl (K := fun x => W x * conj (W' (x * y))) fun s x => by
      rw [mul_assoc, hW, hW', map_mul, Complex.conj_conj, mul_mul_mul_comm, conj_mul_self, one_mul]
  simp only [h2] at key
  refine mul_left_cancel₀ hc' (Eq.trans ?_ (key.trans h1))
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by ring)

end Twist

section Functions

variable [PAdicField F] (d : GGPData F) {μ : UnitaryRep (GL (Fin (d.r + 1)) F)}
  (ℓ : Module.Dual ℂ ↥(smoothVectors μ))

/-- `W_w` on `H_Q̄/F^×`. -/
private def auxBarWhit (w : ↥(smoothVectors μ)) (y : ↥d.auxStab ⧸ d.auxCent) : ℂ :=
  whittakerFn ℓ w (d.auxBarMirabolic y : GL (Fin (d.r + 1)) F)

/-- `f ∘ auxToG` on `H_Q̄/F^×`. -/
private def auxBarFun (f : ↥d.G → ℂ) (y : ↥d.auxStab ⧸ d.auxCent) : ℂ :=
  f (d.auxToG (Quotient.out y))

variable {d} {ℓ}

private theorem auxBarWhit_mul {ψ : NontrivialAddChar F}
    (hℓ : ℓ ∈ whittakerForms (ψ.scale (-d.ν)) μ) (w : ↥(smoothVectors μ)) (s : ↥d.auxBarH)
    (x : ↥d.auxStab ⧸ d.auxCent) :
    d.auxBarWhit ℓ w ((s : ↥d.auxStab ⧸ d.auxCent) * x) =
      conj (d.auxBarXi ψ s : ℂ) * d.auxBarWhit ℓ w x := by
  rw [conj_auxBarXi]
  refine Eq.trans ?_ (hℓ (d.auxBarUnip s) (smoothAction μ (d.auxBarMirabolic x) w))
  change ℓ (smoothAction μ (d.auxBarMirabolic (s * x)) w) = _
  rw [map_mul, Subgroup.coe_mul, smoothAction, map_mul]
  rfl

private theorem measurable_auxBarWhit (w : ↥(smoothVectors μ)) :
    Measurable (d.auxBarWhit ℓ w) :=
  Continuous.measurable
    ((QuotientGroup.isOpenQuotientMap_mk (N := d.auxCent)).isQuotientMap.continuous_iff.2
      ((isLocallyConstant_whittakerFn ℓ w).continuous.comp d.continuous_auxProj.fst))

private theorem measurable_auxBarFun {χ : CentralCharOn d} {f : ↥d.G → ℂ}
    (hχ : IsChiEquivariant d χ f) (hf : IsLocallyConstant f) : Measurable (d.auxBarFun f) :=
  Continuous.measurable
    ((QuotientGroup.isOpenQuotientMap_mk (N := d.auxCent)).isQuotientMap.continuous_iff.2
      ((hf.continuous.comp d.isClosedEmbedding_auxToG.continuous).congr fun y =>
        (apply_auxToG_out hχ y).symm))

end Functions

section Measures

variable [PAdicField F] {d : GGPData F}

/-- The Haar measure of `H̃/A_{G̃,H̃}` on `auxBarH`. -/
private def auxBarHaar (d : GGPData F) (e : ↥d.auxBarH ≃ₜ* d.HmodAGH) : Measure ↥d.auxBarH :=
  (haar : Measure d.HmodAGH).map e.symm

private instance (e : ↥d.auxBarH ≃ₜ* d.HmodAGH) : (d.auxBarHaar e).IsHaarMeasure := by
  have : IsTopologicalGroup d.HmodAGH := inferInstance
  exact ContinuousMulEquiv.isHaarMeasure_map (G := d.HmodAGH) haar e.symm

private instance (e : ↥d.auxBarH ≃ₜ* d.HmodAGH) : (d.auxBarHaar e).IsMulRightInvariant := by
  have := d.isMulRightInvariant_haar_HmodAGH
  have hem : Measurable e.symm := e.symm.continuous.measurable
  have : MeasurableMul d.HmodAGH := inferInstance
  exact Measure.isMulRightInvariant_map (G := d.HmodAGH) e.symm.toMulEquiv.toMulHom hem
    e.symm.surjective

private theorem integral_auxBarHaar (e : ↥d.auxBarH ≃ₜ* d.HmodAGH) (g : ↥d.auxBarH → ℂ) :
    ∫ s, g s ∂d.auxBarHaar e = ∫ q : d.HmodAGH, g (e.symm q) ∂haar :=
  e.symm.toHomeomorph.measurableEmbedding.integral_map _

private theorem lintegral_auxBarHaar (e : ↥d.auxBarH ≃ₜ* d.HmodAGH) (g : ↥d.auxBarH → ℝ≥0∞) :
    ∫⁻ s, g s ∂d.auxBarHaar e = ∫⁻ q : d.HmodAGH, g (e.symm q) ∂haar :=
  e.symm.toHomeomorph.measurableEmbedding.lintegral_map _

end Measures

section Unfold

variable [PAdicField F] {d : GGPData F} (ψ : NontrivialAddChar F) {e : ↥d.auxBarH ≃ₜ* d.HmodAGH}
  (he : d.IsAuxBarHEquiv e)
  {χ : CentralCharOn d} {IW : d.IwasawaDatum} {f : ↥d.G → ℂ}
include ψ he

private theorem auxBarFun_symm (hχ : IsChiEquivariant d χ f) (γ γ' : GL (Fin d.r) F)
    (q : d.HmodAGH) :
    d.auxBarFun f ((d.auxBarLevi γ)⁻¹ * (e.symm q : ↥d.auxStab ⧸ d.auxCent) * d.auxBarLevi γ') =
      f ((d.mirabLift γ)⁻¹ * (Quotient.out q : ↥d.H) * d.mirabLift γ') :=
  (auxBarXi_symm ψ he q).2 hχ (d.auxLevi (γ, 1)) (d.auxLevi (γ', 1))

/-- The integral over `auxBarH` at the lifts of `γ` and `γ'` is `𝒫_{H̃,ξ̃}(f(γ⁻¹ · γ'))`. -/
private theorem integral_auxBarFun_auxBarLevi (hf : f ∈ d.WeakSchwartzChi χ IW)
    (hfc : HasCompactSupportModAG d f) (γ γ' : GL (Fin d.r) F) :
    ∫ s : ↥d.auxBarH, d.auxBarFun f ((d.auxBarLevi γ)⁻¹ * (s : ↥d.auxStab ⧸ d.auxCent) *
      d.auxBarLevi γ') * (d.auxBarXi ψ s : ℂ) ∂d.auxBarHaar e =
      d.xiIntegral χ ψ IW fun g => f ((d.mirabLift γ)⁻¹ * g * d.mirabLift γ') := by
  have hχ := (mem_weakSchwartzChi_iff.1 hf).2.1
  rw [xiIntegral_eq_integral_of_exists (existsUnique_isXiExtension d χ ψ IW).exists
    (translate_mem_HCSchwartzChi_of_hasCompactSupportModAG hf hfc _ _), integral_auxBarHaar]
  refine integral_congr_ae (.of_forall fun q => ?_)
  exact congrArg₂ (· * ·) (auxBarFun_symm ψ he hχ γ γ' q) (auxBarXi_symm ψ he q).1

private theorem lintegral_auxBarFun_auxBarLevi
    (hχ : IsChiEquivariant d χ f) (γ γ' : GL (Fin d.r) F) :
    ∫⁻ s : ↥d.auxBarH, ‖d.auxBarFun f ((d.auxBarLevi γ)⁻¹ * (s : ↥d.auxStab ⧸ d.auxCent) *
      d.auxBarLevi γ')‖ₑ ∂d.auxBarHaar e = ∫⁻ h : d.HmodAGH,
        ‖f ((d.mirabLift γ)⁻¹ * (Quotient.out h : ↥d.H) * d.mirabLift γ')‖ₑ ∂haar := by
  rw [lintegral_auxBarHaar]
  refine lintegral_congr fun q => ?_
  exact congrArg _ (auxBarFun_symm ψ he hχ γ γ' q)

omit he in
/-- The Haar measure of `H̃/A_{G̃,H̃}` on `auxBarH`, and the integrals of `f ∘ auxToG` for it. -/
private theorem exists_measure_auxBarH (d : GGPData F) :
    ∃ μS : Measure ↥d.auxBarH, μS.IsHaarMeasure ∧ μS.IsMulRightInvariant ∧
      (∀ (χ : CentralCharOn d) (IW : d.IwasawaDatum), ∀ f ∈ d.WeakSchwartzChi χ IW,
        HasCompactSupportModAG d f → ∀ γ γ' : GL (Fin d.r) F,
          ∫ s : ↥d.auxBarH, d.auxBarFun f ((d.auxBarLevi γ)⁻¹ * (s : ↥d.auxStab ⧸ d.auxCent) *
            d.auxBarLevi γ') * (d.auxBarXi ψ s : ℂ) ∂μS =
            d.xiIntegral χ ψ IW fun g => f ((d.mirabLift γ)⁻¹ * g * d.mirabLift γ')) ∧
      ∀ (χ : CentralCharOn d) (f : ↥d.G → ℂ), IsChiEquivariant d χ f → ∀ γ γ' : GL (Fin d.r) F,
        ∫⁻ s : ↥d.auxBarH, ‖d.auxBarFun f ((d.auxBarLevi γ)⁻¹ * (s : ↥d.auxStab ⧸ d.auxCent) *
          d.auxBarLevi γ')‖ₑ ∂μS = ∫⁻ h : d.HmodAGH,
            ‖f ((d.mirabLift γ)⁻¹ * (Quotient.out h : ↥d.H) * d.mirabLift γ')‖ₑ ∂haar := by
  obtain ⟨e, he⟩ := exists_isAuxBarHEquiv d
  exact ⟨d.auxBarHaar e, inferInstance, inferInstance,
    fun _ _ _ hf hfc => integral_auxBarFun_auxBarLevi ψ he hf hfc,
    fun _ _ hχ => lintegral_auxBarFun_auxBarLevi ψ he hχ⟩

omit ψ he in
private theorem auxBarWhit_auxBarLevi_mul {μ : UnitaryRep (GL (Fin (d.r + 1)) F)}
    (ℓ : Module.Dual ℂ ↥(smoothVectors μ)) (w' : ↥(smoothVectors μ)) (γ : GL (Fin d.r) F)
    (y : ↥d.auxStab ⧸ d.auxCent) : d.auxBarWhit ℓ w' (d.auxBarLevi γ * y) =
      whittakerFn ℓ (smoothAction μ (d.auxProj (Quotient.out y)).1 w') (leftCornerGL γ 0) := by
  have hy : (d.auxBarMirabolic y : GL (Fin (d.r + 1)) F) = (d.auxProj (Quotient.out y)).1 := by
    conv_lhs => rw [← Quotient.out_eq y]
    rfl
  rw [auxBarWhit, map_mul, Subgroup.coe_mul, auxBarMirabolic_auxBarLevi, hy, whittakerFn,
    whittakerFn, smoothAction, map_mul]
  rfl

end Unfold

/-! ## 11. `𝒫² = c 𝒫¹` -/

section PAdic3

variable [PAdicField F] {d : GGPData F} [MeasurableSpace (GL (Fin d.r) F)]
  [BorelSpace (GL (Fin d.r) F)] [MeasurableSpace (GL (Fin (d.r + 1)) F)]
  [BorelSpace (GL (Fin (d.r + 1)) F)]
  {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} (hμ : IsTempered μ) (ψ : NontrivialAddChar F)
  {ℓ : Module.Dual ℂ ↥(smoothVectors μ)} (hℓ : ℓ ∈ whittakerForms (ψ.scale (-d.ν)) μ)
  (μU : Measure ↥(upperUnitriangularGroup (Fin d.r) F)) [μU.IsHaarMeasure]
  {m : Measure (CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype)}
  (hm : IsWeilMeasure (upperUnitriangularGroup (Fin d.r) F).subtype haar μU m)

omit [MeasurableSpace (GL (Fin (d.r + 1)) F)] [BorelSpace (GL (Fin (d.r + 1)) F)] in
/-- The invariant measure of `H̃\H_Q̄`, as the image of that of `N_r\GL_r`. -/
private theorem exists_isWeilMeasure_auxBar
    (hm : IsWeilMeasure (upperUnitriangularGroup (Fin d.r) F).subtype haar μU m) :
    ∀ (μS : Measure ↥d.auxBarH) [μS.IsHaarMeasure] [μS.IsMulRightInvariant],
      ∃ (ē : CosetSpace (upperUnitriangularGroup (Fin d.r) F).subtype ≃ₜ
          CosetSpace d.auxBarH.subtype) (c : ℝ≥0∞),
        (∀ y, ē (CosetSpace.mk _ (d.auxBarProj y)) = CosetSpace.mk _ y) ∧ c ≠ 0 ∧ c ≠ ∞ ∧
        SigmaFinite (c • m.map ē) ∧ IsWeilMeasure d.auxBarH.subtype
          ((haar : Measure (↥d.auxStab ⧸ d.auxCent)).withDensity fun y =>
            (modularCharacter y : ℝ≥0∞)) μS (c • m.map ē) := by
  intro μS _ _
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have := isMulRightInvariant_unitriangular μU
  have hψ := d.isOpenQuotientMap_auxBarProj
  have hSES : TopologicalGroup.IsSES d.auxBarProj.ker.subtype d.auxBarProj :=
    .ofIsOpenQuotientMap hψ _ (isClosed_singleton.preimage hψ.continuous) fun _ => Iff.rfl
  let ē := (CosetSpace.quotHomeomorphOfSES hSES (upperUnitriangularGroup (Fin d.r) F)).symm
  have hē : ∀ y, ē (CosetSpace.mk _ (d.auxBarProj y)) = CosetSpace.mk _ y := fun y =>
    (Homeomorph.symm_apply_eq _).2 rfl
  obtain ⟨c, hc0, hc, hw⟩ := d.isWeilMeasure_auxBar haar μS μU hm ē hē
  have : IsFiniteMeasureOnCompacts (c • m.map ē) := by
    have hw' := hw
    rw [← Measure.inv_eq_withDensity_modularCharacter_of_regular] at hw'
    exact hw'.isFiniteMeasureOnCompacts continuous_subtypeVal
      d.isClosed_auxBarH.isClosedEmbedding_subtypeVal
  exact ⟨ē, c, hē, hc0, hc, SigmaFinite.of_isFiniteMeasureOnCompacts _, hw⟩

include hμ hℓ hm

/-- The double integral of the absolute values, for `f` compactly supported modulo `A_G̃`. -/
private theorem lintegral_lintegral_lt_top {χ : CentralCharOn d} (IW : d.IwasawaDatum)
    (w w' : ↥(smoothVectors μ)) {f : ↥d.G → ℂ} (hf : IsLocallyConstant f)
    (hχ : IsChiEquivariant d χ f) (hfc : HasCompactSupportModAG d f) :
    ∫⁻ q, ∫⁻ q', ‖whittakerFn ℓ w (leftCornerGL (CosetSpace.out _ q) 0)‖ₑ *
        ‖whittakerFn ℓ w' (leftCornerGL (CosetSpace.out _ q') 0)‖ₑ *
      (∫⁻ h : d.HmodAGH, ‖f ((d.mirabLift (CosetSpace.out _ q))⁻¹ * (Quotient.out h : ↥d.H) *
        d.mirabLift (CosetSpace.out _ q'))‖ₑ ∂haar) *
      ENNReal.ofReal (d.mirabWeight (CosetSpace.out _ q) * d.mirabWeight (CosetSpace.out _ q'))
        ∂m ∂m < ∞ := by
  obtain ⟨C₀, hC₀, h1⟩ := exists_compact_mem_nhds (1 : ↥d.G)
  have hC₀' : (interior C₀).Nonempty := ⟨1, mem_interior_iff_mem_nhds.2 h1⟩
  obtain ⟨N, C, hC, h⟩ := exists_lintegral_translate_le IW hC₀ hC₀' hf hχ hfc
  let Φ : ↥(smoothVectors μ) → GL (Fin d.r) F → ℝ := fun w γ =>
    ‖whittakerFn ℓ w (leftCornerGL γ 0)‖ * (d.xiHG C₀ (d.mkHG (d.mirabLift γ)) *
      d.logNormHG (d.mkHG (d.mirabLift γ)) ^ N * d.mirabWeight γ)
  have hΦ : ∀ w, ∫⁻ q, ENNReal.ofReal (Φ w (CosetSpace.out _ q)) ∂m < ∞ := fun w =>
    (integrable_whittakerFn_mul_xiHG hμ ψ hℓ μU hm hC₀ hC₀' N w).lintegral_lt_top
  have hX : ∀ γ, 0 ≤ d.xiHG C₀ (d.mkHG (d.mirabLift γ)) *
      d.logNormHG (d.mkHG (d.mirabLift γ)) ^ N := fun γ =>
    mul_nonneg (d.xiHG_nonneg _ _) (pow_nonneg (zero_le_one.trans (d.one_le_logNormHG _)) _)
  have hle : ∀ γ γ', ‖whittakerFn ℓ w (leftCornerGL γ 0)‖ₑ *
      ‖whittakerFn ℓ w' (leftCornerGL γ' 0)‖ₑ * (∫⁻ h : d.HmodAGH, ‖f ((d.mirabLift γ)⁻¹ *
        (Quotient.out h : ↥d.H) * d.mirabLift γ')‖ₑ ∂haar) *
      ENNReal.ofReal (d.mirabWeight γ * d.mirabWeight γ') ≤
        ENNReal.ofReal C * (ENNReal.ofReal (Φ w γ) * ENNReal.ofReal (Φ w' γ')) := fun γ γ' => by
    have h2 := (d.mirabWeight_pos γ).le
    have h3 := (d.mirabWeight_pos γ').le
    have h4 := hX γ
    have h5 := hX γ'
    refine (mul_le_mul_left (mul_le_mul_right (h _ _) _) _).trans_eq ?_
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC]
    congr 1
    simp only [Φ]
    ring
  refine (lintegral_mono fun q => lintegral_mono fun q' => hle _ _).trans_lt ?_
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_mul_const' _ _ (hΦ w').ne]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (hΦ w) (hΦ w'))

/-- **`𝒫² = c 𝒫¹` on the functions of compact support modulo `A_G̃`** (Beuzart-Plessis, Astérisque
418, (7.4.15)-(7.4.16), pp. 176-178; Thesis, proof of Prop. 9.3.7). -/
theorem exists_mirabolicIntegral_eq_of_hasCompactSupportModAG (hℓ0 : ℓ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (χ : CentralCharOn d) (IW : d.IwasawaDatum) (w w' : ↥(smoothVectors μ)),
      ∀ f ∈ d.WeakSchwartzChi χ IW, HasCompactSupportModAG d f →
        d.mirabolicIntegral μ w w' f = c * d.whittakerExpansion χ ψ IW m
          (fun γ => whittakerFn ℓ w (leftCornerGL γ 0))
          (fun γ => whittakerFn ℓ w' (leftCornerGL γ 0)) f := by
  have := isMulRightInvariant_unitriangular μU
  obtain ⟨C, hC, hW⟩ := waldspurger2010_lemme_3_7_ii_top (ψ.scale (-d.ν)) hμ hℓ hℓ0 μU hm
  obtain ⟨μS, _, _, hS1, hS2⟩ := exists_measure_auxBarH ψ d
  have hν := exists_isWeilMeasure_auxBar (d := d) μU hm
  obtain ⟨ē, c, hē, hc0, hc, hσ, hw⟩ := hν μS
  have hcpos := ENNReal.toReal_pos hc0 hc
  refine ⟨c.toReal / C, by positivity, fun χ IW w w' f hf hfc => ?_⟩
  obtain ⟨⟨K', hK'o, -, hfK⟩, hχ, -⟩ := mem_weakSchwartzChi_iff.1 hf
  have hfl : IsLocallyConstant f :=
    isLocallyConstant_of_mul_right_invariant hK'o fun g k hk => (hfK k hk g).2
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have key := integral_mul_coefficient_eq_of_transport (d.auxBarXi ψ) μS
    d.isClosed_auxBarH haar d.modularCharacter_auxBarH hw hc0 hc
    (l := fun q => d.auxBarLevi (CosetSpace.out _ q)) (integral_transport hē c)
    (lintegral_transport hē c) (auxBarWhit_mul hℓ w) (auxBarWhit_mul hℓ w')
    (measurable_auxBarWhit w) (measurable_auxBarWhit w') (measurable_auxBarFun hχ hfl) (by
      simp only [hS2 χ f hχ, rpow_modularCharacter_auxBarLevi,
        auxBarWhit, auxBarMirabolic_auxBarLevi]
      exact lintegral_lintegral_lt_top hμ ψ hℓ μU hm IW w w' hfl hχ hfc)
  simp only [hS1 χ IW f hf hfc, rpow_modularCharacter_auxBarLevi,
    auxBarWhit_auxBarLevi_mul] at key
  simp only [auxBarWhit, auxBarMirabolic_auxBarLevi, fun w'' => (hW w w'').2] at key
  have h2 : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC.ne'
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff h2, mul_comm _ (C : ℂ)]
  refine Eq.trans ?_ key
  rw [mirabolicIntegral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [auxBarFun, Real.sqrt_eq_rpow]
  change _ = _ * (_ * ⟪μ.ρ (d.auxProj (Quotient.out y)).1 w', w⟫_ℂ) * _
  ring

end PAdic3

end GGPData

end GSpinGGP
