/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.Lie
import GSpinGGP.TraceFormula.WeakCartan

/-!
# The log-norms modulo `A_{G,H}` and modulo `A_G` agree on `H`

For `h ∈ H(F)` one has `σ_{A_{G,H}\G}(h) ≪ σ_{A_G\G}(h)`
(`GGPData.exists_logNormMod_le_logNormModAG`); the opposite inequality holds on all of `G(F)`
because `A_{G,H} ⊆ A_G` (`GGPData.logNormModAG_le_logNormMod`).  This is BP §1.2 (Kottwitz, Clay
Math. Proc. 4, Prop. 18.1) for the closed embedding `A_{G,H}\H → A_G\G`; here it is proved
directly.

Let `a ∈ A_G(F)` and `h = (x, x n)` with `x ∈ GSpin(W)`, `n ∈ N`.  If `V` is not a hyperbolic
plane then `a` acts trivially on `V`, so `σ(a h)` bounds the image of `h` in `SO(V)`, and hence its
image in `SO(W)`, the compression of the former to `W`.  So `σ(z h) ≪ σ(a h)` for some scalars
`z = (c₁, c₂)`.  The ratio `c₂/c₁` is bounded because the element `(c₂/c₁) n` of `C(V)` has trace
`(c₂/c₁) dim C(V)`, and `z` can be replaced by `(c₁, c₁) ∈ A_{G,H}`.  If `V` is a hyperbolic plane
then `H = A_{G,H}`.
-/

noncomputable section

open Module CliffordAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- `σ_{A_G\G} ≤ σ_{A_{G,H}\G}`. -/
theorem logNormModAG_le_logNormMod (g : ↥d.G) : d.logNormModAG g ≤ d.logNormMod g :=
  le_ciInf fun s => d.isLogNorm_logNormG.infLeft_le_of_mem d.AG (d.AGH_le_AG s.2) g

/-- For `h ∈ H`, `P_W(h_W)` is the compression of `P_V(h_V)` to `W`. -/
private theorem specP_snd_inl_fst {h : ↥d.G} (hh : h ∈ d.H) (w : Fin d.m → F) :
    (specP d.QV (d.snd h) (w, 0)).1 = specP d.QW (d.fst h) w := by
  have h0 := congrArg Prod.fst (d.pi0_specP_N_iota0 hh (w, 0))
  have e : d.iota0 (w, 0) = (w, 0) := by rw [iota0_apply]; simp
  rw [e] at h0
  rw [specP_snd_eq_extZ_mul_nPart, mul_apply_eq_comp]
  exact congrArg (specP d.QW (d.fst h)) h0

/-- For `h ∈ H` the image in `SO(W)` is bounded by the image in `SO(V)`. -/
private theorem glMaxNorm_fst_le {h : ↥d.G} (hh : h ∈ d.H) :
    glMaxNorm (specP d.QW (d.fst h)) ≤ glMaxNorm (specP d.QV (d.snd h)) := by
  have hnorm : ∀ w : Fin d.m → F, ‖((w, 0) : d.V)‖ = ‖w‖ := fun w => by
    rw [Prod.norm_def]; simp
  refine glMaxNorm_le_of_bound _ (one_le_glMaxNorm _) (fun w => ?_) (fun w => ?_)
  · rw [← d.specP_snd_inl_fst hh, ← hnorm w]
    exact (norm_fst_le _).trans (norm_apply_le_glMaxNorm _ _)
  · have e := d.specP_snd_inl_fst (d.H.inv_mem hh) w
    rw [map_inv, map_inv, map_inv, map_inv] at e
    rw [← e, ← hnorm w]
    exact (norm_fst_le _).trans (norm_inv_apply_le_glMaxNorm _ _)

/-- **The ratio of the scalars is bounded**: `|c₂/c₁| ≤ K ‖(c₁, c₂) h‖²` for `h ∈ H`, by the
trace of `(c₂/c₁) n(h)` on `C(V)`. -/
private theorem exists_norm_ratio_le : ∃ K, 0 ≤ K ∧ ∀ h ∈ d.H, ∀ c₁ c₂ : Fˣ,
    ‖(c₂ / c₁ : F)‖ ≤ K * maxNorm F d.G (d.scalarPair c₁ c₂ * h) ^ 2 := by
  let inc := (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)).toLinearMap
  let tr : CliffordAlgebra d.QV →ₗ[F] F :=
    LinearMap.trace F _ ∘ₗ (LinearMap.mul F (CliffordAlgebra d.QV))
  obtain ⟨C, hC, hC'⟩ := d.exists_max_norm_lmulPi_le
  obtain ⟨K₁, hK₁, h₁⟩ := LinearMap.exists_norm_le_mul_norm_of_injective (lmulPiₗ F)
    (lmulPiₗ F ∘ₗ inc) (lmulPi_injective F (A := CliffordAlgebra d.QW))
  obtain ⟨K₂, hK₂, h₂⟩ := LinearMap.exists_norm_le_mul_norm_of_injective (lmulPiₗ F)
    tr (lmulPi_injective F (A := CliffordAlgebra d.QV))
  set D : F := (finrank F (CliffordAlgebra d.QV) : F)
  have hD : 0 < ‖D‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 finrank_pos.ne')
  refine ⟨K₂ * (K₁ * C * C) / ‖D‖, by positivity, fun h hh c₁ c₂ => ?_⟩
  set g := d.scalarPair c₁ c₂ * h
  set M := maxNorm F d.G g
  have hM0 : 0 ≤ M := zero_le_one.trans (one_le_maxNorm _ _)
  -- the two factors of `y = incl(g_W)⁻¹ g_V = (c₂/c₁) n(h)`
  set a : CliffordAlgebra d.QW :=
    ((((d.fst g)⁻¹ : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
  set b : CliffordAlgebra d.QV :=
    (((d.snd g : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)
  have ha : ‖lmulPi F a‖ ≤ C * M := (le_max_left _ _).trans ((hC' _).trans
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hC))
  have hb : ‖lmulPi F b‖ ≤ C * M := (le_max_right _ _).trans ((hC' _).trans
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hC))
  have hy : inc a * b = (c₂ / c₁ : F) •
      ((d.nPart h : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) := by
    have hn : d.nPart g = scalarGSpin d.QV (c₂ / c₁) * d.nPart h := by
      have e1 : d.fst g = scalarGSpin d.QW c₁ * d.fst h := by rw [map_mul]; rfl
      have e2 : d.snd g = scalarGSpin d.QV c₂ * d.snd h := by rw [map_mul]; rfl
      have hc := (scalarGSpin_commute d.QV (c₂ / c₁) (d.incl (d.fst h))⁻¹).eq
      rw [nPart, nPart, e1, e2, map_mul, incl_scalarGSpin, ← mul_assoc _ (d.incl (d.fst h))⁻¹, hc,
        div_eq_inv_mul, map_mul, map_inv, mul_inv_rev]
      simp only [mul_assoc]
    have := congrArg (fun y : GSpin d.QV =>
      ((y : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) hn
    refine Eq.trans ?_ (this.trans ?_)
    · rw [nPart, ← map_inv]; rfl
    · rw [Algebra.smul_def, ← Units.val_div_eq_div_val]; rfl
  have htr : tr (inc a * b) = (c₂ / c₁ : F) * D := by
    have := d.trace_map_inl_mul_N 1 hh
    rw [map_one, one_mul, LinearMap.mulLeft_one, ← Module.End.one_eq_id,
      LinearMap.trace_one] at this
    rw [hy, map_smul, smul_eq_mul]
    exact congrArg _ this
  have hle : ‖(c₂ / c₁ : F)‖ * ‖D‖ ≤ K₂ * (K₁ * (C * M) * (C * M)) := by
    rw [← norm_mul, ← htr]
    refine (h₂ _).trans (mul_le_mul_of_nonneg_left ?_ hK₂)
    change ‖lmulPi F (inc a * b)‖ ≤ _
    rw [lmulPi_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul ((h₁ a).trans (mul_le_mul_of_nonneg_left ha hK₁)) hb
      (norm_nonneg _) (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ hD]
  exact hle.trans_eq (by ring)

/-- `‖L_c‖ ≤ |c|` for a scalar `c`. -/
private theorem norm_lmulPi_algebraMap_le {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]
    [TopologicalSpace A] [IsModuleTopology F A] (c : F) : ‖lmulPi F (algebraMap F A c)‖ ≤ ‖c‖ := by
  rw [Algebra.algebraMap_eq_smul_one]
  change ‖lmulPiₗ F (c • (1 : A))‖ ≤ _
  rw [map_smul, norm_smul]
  refine mul_le_of_le_one_right (norm_nonneg c) ?_
  change ‖lmulPi F (1 : A)‖ ≤ 1
  rw [lmulPi_one]
  exact ContinuousLinearMap.norm_id_le

/-- `‖(1, s)‖ ≪ max(1, |s|, |s⁻¹|)`. -/
private theorem exists_maxNorm_scalarPair_le : ∃ K, 1 ≤ K ∧ ∀ s : Fˣ,
    maxNorm F d.G (d.scalarPair 1 s) ≤ K * max 1 (max ‖(s : F)‖ ‖((s⁻¹ : Fˣ) : F)‖) := by
  obtain ⟨C, hC, h⟩ := d.exists_norm_lmulPi_ambient_le
  have hb : ∀ s : Fˣ, ‖lmulPi F (((d.scalarPair 1 s : ↥d.G) : d.ambientˣ) : d.ambient)‖ ≤
      C * max 1 ‖(s : F)‖ := fun s => by
    refine (h _).trans (mul_le_mul_of_nonneg_left (max_le_max ?_ ?_) hC)
    · exact (norm_lmulPi_algebraMap_le (A := CliffordAlgebra d.QW) (1 : F)).trans (by simp)
    · exact norm_lmulPi_algebraMap_le (A := CliffordAlgebra d.QV) (s : F)
  refine ⟨1 + C, by linarith, fun s => ?_⟩
  set B := max 1 (max ‖(s : F)‖ ‖((s⁻¹ : Fˣ) : F)‖)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hinv : (d.scalarPair 1 s)⁻¹ = d.scalarPair 1 s⁻¹ := by
    rw [scalarPair, scalarPair, ← map_inv]; simp
  have hBC : C * B ≤ (1 + C) * B := by nlinarith
  refine max_le (by nlinarith) (max_le ?_ ?_)
  · exact (hb s).trans ((mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (le_max_left _ _)) hC).trans hBC)
  · rw [hinv]
    exact (hb s⁻¹).trans ((mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (le_max_right _ _)) hC).trans hBC)

/-- `σ_{A_{G,H}\G}(h) ≪ σ_G(z h)` for `h ∈ H` and scalars `z = (c₁, c₂)`. -/
private theorem exists_logNormMod_le_scalars : ∃ C, 0 ≤ C ∧ ∀ h ∈ d.H, ∀ z ∈ d.scalars,
    d.logNormMod h ≤ C * d.logNormG (z * h) := by
  obtain ⟨K, hK, hr⟩ := d.exists_norm_ratio_le
  obtain ⟨K', hK', hs⟩ := d.exists_maxNorm_scalarPair_le
  have hKK : 1 ≤ K' * (1 + K) := one_le_mul_of_one_le_of_one_le hK' (by linarith)
  refine ⟨(1 + Real.log (K' * (1 + K)) + (2 : ℕ)) + 1,
    by have := Real.log_nonneg hKK; positivity, fun h hh z hz => ?_⟩
  obtain ⟨⟨c₁, c₂⟩, rfl⟩ := hz
  change d.logNormMod h ≤ _ * d.logNormG (d.scalarPair c₁ c₂ * h)
  set M := maxNorm F d.G (d.scalarPair c₁ c₂ * h) with hMdef
  have hM1 : 1 ≤ M := one_le_maxNorm _ _
  -- `(c₁, c₁) = (1, c₁/c₂) (c₁, c₂)`
  have e : d.scalarPair c₁ c₁ * h = d.scalarPair 1 (c₁ / c₂) * (d.scalarPair c₁ c₂ * h) := by
    rw [← mul_assoc]
    congr 1
    simp only [scalarPair, ← map_mul, Prod.mk_mul_mk, one_mul, div_mul_cancel]
  have hinv : maxNorm F d.G (d.scalarPair c₁⁻¹ c₂⁻¹ * h⁻¹) = M := by
    rw [hMdef, ← maxNorm_inv, mul_inv_rev, inv_inv]
    have hc : (d.scalarPair c₁⁻¹ c₂⁻¹)⁻¹ = d.scalarPair c₁ c₂ := by
      rw [scalarPair, scalarPair, ← map_inv]; simp
    rw [hc, Subgroup.mem_center_iff.1 (d.AG_le_center (d.scalarPair_mem_AG c₁ c₂)) h]
  have h1 : ‖((c₁ / c₂ : Fˣ) : F)‖ ≤ K * M ^ 2 := by
    have := hr h⁻¹ (d.H.inv_mem hh) c₁⁻¹ c₂⁻¹
    rw [hinv] at this
    simpa [div_eq_mul_inv, mul_comm] using this
  have h2 : ‖(((c₁ / c₂)⁻¹ : Fˣ) : F)‖ ≤ K * M ^ 2 := by
    simpa using hr h hh c₁ c₂
  have hbd : maxNorm F d.G (d.scalarPair 1 (c₁ / c₂)) ≤ K' * (1 + K) * M ^ 2 := by
    refine (hs _).trans ?_
    rw [mul_assoc]
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
    exact mul_le_mul_of_nonneg_left (max_le (by nlinarith)
      (max_le (by nlinarith) (by nlinarith))) (by linarith)
  have hmem : d.scalarPair c₁ c₁ ∈ d.AGH := ⟨c₁, d.diag_scalarGSpin c₁⟩
  calc d.logNormMod h ≤ d.logNormG (d.scalarPair c₁ c₁ * h) :=
        d.isLogNorm_logNormG.infLeft_le_of_mem d.AGH hmem h
    _ ≤ d.logNormG (d.scalarPair 1 (c₁ / c₂)) + d.logNormG (d.scalarPair c₁ c₂ * h) := by
        rw [e]; exact d.logNormG_mul_le _ _
    _ ≤ (1 + Real.log (K' * (1 + K)) + (2 : ℕ)) * d.logNormG (d.scalarPair c₁ c₂ * h) +
          d.logNormG (d.scalarPair c₁ c₂ * h) := by
        gcongr
        exact one_add_log_le_of_le_mul_pow (one_le_maxNorm _ _) hM1 hKK hbd
    _ = _ := by ring

/-- **`σ_{A_{G,H}\G} ≪ σ_{A_G\G}` on `H(F)`** (BP §1.2 for `A_{G,H}\H ↪ A_G\G`). -/
theorem exists_logNormMod_le_logNormModAG :
    ∃ C, 0 ≤ C ∧ ∀ h ∈ d.H, d.logNormMod h ≤ C * d.logNormModAG h := by
  by_cases hV : IsHypPlane d.QV
  · -- `H = A_{G,H}`
    refine ⟨d.logNormMod 1, d.isLogNorm_logNormMod.nonneg 1, fun h hh => ?_⟩
    obtain ⟨c, hc⟩ := HypVAux.gspinW_mem_range hV (d.fst h)
    have hmem : h ∈ d.AGH :=
      ⟨c, by rw [d.eq_diag_fst_of_r_eq_zero (HypVAux.m_r_of_isHypPlane hV).2 hh, ← hc]; rfl⟩
    have := d.logNormModSub_mul_left d.AGH hmem 1
    rw [mul_one] at this
    exact this.le.trans (le_mul_of_one_le_right (d.isLogNorm_logNormMod.nonneg 1)
      (d.isLogNorm_logNormModAG.one_le h))
  obtain ⟨C₁, hC₁, h₁⟩ := d.exists_logNormMod_le_scalars
  obtain ⟨C₂, hC₂, h₂⟩ := d.exists_logNorm_scalars_mul_le
  obtain ⟨C₃, hC₃, h₃⟩ := d.exists_logNormSO_Pbar_le
  refine ⟨C₁ * (C₂ * C₃), by positivity, fun h hh => ?_⟩
  obtain ⟨z, hz, hzh⟩ := h₂ h
  -- `σ_{SO}(P̄ h) ≤ σ_{SO}(P̄ (a h))` for `a ∈ A_G`
  have key : d.logNormSO (d.Pbar h) ≤ C₃ * d.logNormModAG h := by
    rw [logNormModAG, logNormModSub, infLeft, Real.mul_iInf_of_nonneg hC₃]
    refine le_ciInf fun a => (?_ : _ ≤ d.logNormSO (d.Pbar (a * h))).trans (h₃ _)
    have hsnd : specP d.QV (d.snd (a * h)) = specP d.QV (d.snd h) := by
      have := congrArg Subtype.val (d.Pbar_snd_eq_one_of_mem_AG hV a.2)
      rw [Pbar_snd] at this
      rw [map_mul, map_mul, this]
      exact one_mul _
    rw [logNormSO, logNormSO, Pbar_fst, Pbar_snd, Pbar_fst, Pbar_snd, hsnd,
      max_eq_right (d.glMaxNorm_fst_le hh)]
    gcongr
    · exact zero_lt_one.trans_le (one_le_glMaxNorm _)
    · exact le_max_right _ _
  calc d.logNormMod h ≤ C₁ * d.logNormG (z * h) := h₁ h hh z hz
    _ ≤ C₁ * (C₂ * (C₃ * d.logNormModAG h)) := by
        gcongr
        exact hzh.trans (by gcongr)
    _ = _ := by ring

end GGPData

end GSpinGGP
