/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.MirabolicTripleExists
import GSpinGGP.Foundations.HypPlane

/-!
# Audit of `glLift` and of the mirabolic triple

For `dim Z' = 1` the lift of `t ∈ GL₁` is the explicit element `f e + t e f` of `C(V)`
(`glLift_scalar_eq_hypGSpin`).  On `V = ⟨z₋₁, z₀, z₁⟩`, whose group `GSpin(V)` is `GL₂`, it scales
`z₁` by `t`, `z₋₁` by `t⁻¹`, fixes `z₀`, and has similitude norm `t`: it is `diag(t, 1)`
(`rankOne_glLift`).

The datum `rankTwo` has `dim W̃ = 1` and `r = 2`, so `dim Z' = 3`, `dim Ṽ = 6` and `dim V₁ = 7`:
* `rankTwo_glLift`: the lift of the transvection `1 + c E₀₁`, its action and its norm;
* `rankTwo_range_auxProj_ne_top`, `rankTwo_ker_auxProj_ne_bot`: the image of `auxProj` is a proper
  subgroup, and its kernel `U^♮` contains `1 + z₂ z₁ ≠ 1`;
* `rankTwo_lam_surjective`: `λ̃` takes every value on `H̃`;
* `rankTwo_exists_auxData`: a datum recovered from `(V₁, Z')` has `d'.r + 1 = 3` and `d'.ν = −ν₁`.

Any field with `2` invertible.
-/

noncomputable section

open CliffordAlgebra Matrix QuadraticMap

namespace GSpinGGP.Sanity

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- **`glLift` on a line is the explicit one-parameter torus** `t ↦ f e + t e f`. -/
theorem glLift_scalar_eq_hypGSpin {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : IsNondeg Q) {W : Submodule K V} {e f : Fin 1 → V}
    (hF : IsHypFrame Q W e f) (he : Q (e 0) = 0) (hf : Q (f 0) = 0)
    (hp : polar Q (f 0) (e 0) = 1) (t : Kˣ) :
    glLift hQ hF (GeneralLinearGroup.scalar (Fin 1) t) = hypGSpin hf he hp t := by
  refine (glLift_eq_iff hQ hF).2 ⟨fun j => ?_, fun j => ?_, fun w hw => ?_, ?_⟩
  · obtain rfl := Subsingleton.elim j 0
    rw [specP_hypGSpin, polar_self, he, hp]
    simp [sub_smul]
  · obtain rfl := Subsingleton.elim j 0
    rw [specP_hypGSpin, polar_self, hf, polar_comm, hp]
    simp only [smul_zero, zero_smul, add_zero, one_smul, sub_smul, add_sub_cancel]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · rw [specP_hypGSpin, polar_comm, ((hF.mem_iff w).1 hw 0).1, polar_comm,
      ((hF.mem_iff w).1 hw 0).2]
    simp
  · refine ⟨fun _ => ((t : K) - 1) • ι Q (f 0), ?_⟩
    have h := ι_mul_ι_add_swap (Q := Q) (f 0) (e 0)
    rw [hp, map_one] at h
    rw [Fin.sum_univ_one, coe_hypGSpin]
    change ι Q (f 0) * ι Q (e 0) + (t : K) • (ι Q (e 0) * ι Q (f 0)) = _
    rw [← h, mul_smul_comm, sub_smul, one_smul]
    abel

/-- The datum `W = 0`, `V = ⟨z₋₁, z₀, z₁⟩`, `q(z₀) = 1`, with `GSpin(V) = GL₂`. -/
def rankOne : GGPData K where
  m := 0
  QW := 0
  nondeg := (isNondeg_iff _).2 fun _ _ => Subsingleton.elim _ _
  r := 1
  ν := 1

/-- **`glLift` on `GL₂`**: the lift of `t` for `Z' = ⟨z₁⟩` has similitude norm `t`, scales `z₁` by
`t` and fixes `z₀`. -/
theorem rankOne_glLift (t : Kˣ) :
    let d := rankOne (K := K)
    let s := glLift d.nondeg_QV d.isHypFrame_flag (GeneralLinearGroup.scalar (Fin 1) t)
    reverse ((s : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) *
        ((s : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) = algebraMap K _ (t : K) ∧
      specP d.QV s (d.zV 1) = (t : K) • d.zV 1 ∧ specP d.QV s (d.zV 0) = d.zV 0 := by
  intro d s
  refine ⟨?_, ?_, specP_glLift_of_mem _ _ _ d.zV_zero_mem_orthFrame⟩
  · refine (reverse_glLift_mul_self d.nondeg_QV d.isHypFrame_flag _).trans ?_
    congr 1
    exact (det_fin_one _).trans (by simp)
  · have h := specP_glLift_e d.nondeg_QV d.isHypFrame_flag
      (GeneralLinearGroup.scalar (Fin 1) t) (0 : Fin 1)
    have h1 : d.flagE (0 : Fin 1) = d.zV 1 := rfl
    change specP d.QV s (d.flagE (0 : Fin 1)) = ∑ i : Fin 1, _ at h
    rw [Fin.sum_univ_one, h1] at h
    exact h.trans (by simp)

/-! ## A datum with `dim Z' = 3` and `W̃ ≠ 0` -/

/-- The datum `W̃ = ⟨1⟩`, `r = 2`, `ν = 1`. -/
def rankTwo : GGPData K where
  m := 1
  QW := splitOddForm 0 1
  nondeg := isNondeg_splitOddForm 0 one_ne_zero
  r := 2
  ν := 1

/-- The transvection `1 + c E₀₁` of `GL₃`. -/
def transvection₀₁ (c : K) : GL (Fin 3) K :=
  .mkOfDetNeZero (transvection 0 1 c) (by rw [det_transvection_of_ne _ _ (by decide)]; simp)

omit [Invertible (2 : K)] in
theorem coe_transvection₀₁ (c : K) : (transvection₀₁ c : Matrix (Fin 3) (Fin 3) K) =
    !![1, c, 0; 0, 1, 0; 0, 0, 1] := by
  change Matrix.transvection 0 1 c = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transvection, Matrix.single]

/-- **`glLift` on a non-scalar matrix**: the lift of `1 + c E₀₁` fixes `e₀`, sends `e₁` to
`e₁ + c e₀` and `f₀` to `f₀ − c f₁`, fixes `W̃`, and has norm `1`. -/
theorem rankTwo_glLift (c : K) :
    let d := rankTwo (K := K)
    let s := glLift d.auxData.nondeg_QV d.isHypFrame_aux (transvection₀₁ c)
    let P := specP d.auxData.QV s
    P (d.auxE (0 : Fin 3)) = d.auxE (0 : Fin 3) ∧
      P (d.auxE (1 : Fin 3)) = d.auxE (1 : Fin 3) + c • d.auxE (0 : Fin 3) ∧
      P (d.auxF (0 : Fin 3)) = d.auxF (0 : Fin 3) - c • d.auxF (1 : Fin 3) ∧
      (∀ w, P (d.auxEmbW w) = d.auxEmbW w) ∧
      reverse ((s : (CliffordAlgebra d.auxData.QV)ˣ) : CliffordAlgebra d.auxData.QV) *
        ((s : (CliffordAlgebra d.auxData.QV)ˣ) : CliffordAlgebra d.auxData.QV) = 1 := by
  intro d s P
  have he (k : Fin 3) : P (d.auxE k) = ∑ i : Fin 3,
      (transvection₀₁ c : Matrix (Fin 3) (Fin 3) K) i k • d.auxE i :=
    specP_glLift_e d.auxData.nondeg_QV d.isHypFrame_aux (transvection₀₁ c) k
  have hf (k : Fin 3) : P (d.auxF k) = ∑ i : Fin 3,
      (((transvection₀₁ c)⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) k i • d.auxF i :=
    specP_glLift_f d.auxData.nondeg_QV d.isHypFrame_aux (transvection₀₁ c) k
  have hinv : (transvection₀₁ c)⁻¹ = transvection₀₁ (-c) := by
    refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
    rw [Units.val_mul, coe_transvection₀₁, coe_transvection₀₁, Units.val_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, fun w => specP_glLift_of_mem _ _ _ ⟨w, rfl⟩, ?_⟩
  · rw [he, coe_transvection₀₁, Fin.sum_univ_three]; simp
  · rw [he, coe_transvection₀₁, Fin.sum_univ_three]; simp [add_comm]
  · rw [hf, hinv, coe_transvection₀₁, Fin.sum_univ_three]; simp [sub_eq_add_neg]
  · refine (reverse_glLift_mul_self d.auxData.nondeg_QV d.isHypFrame_aux _).trans ?_
    exact (congrArg _ (det_transvection_of_ne (0 : Fin 3) 1 (by decide) c)).trans (map_one _)

/-- **The image of `auxProj`** is a proper subgroup when `K` has more than two elements: `t · 1`
does not lie in the mirabolic subgroup for `t ≠ 1`. -/
theorem rankTwo_range_auxProj_ne_top {t : Kˣ} (ht : t ≠ 1) :
    (rankTwo (K := K)).auxProj.range ≠ ⊤ := fun h => by
  have hmem : (GeneralLinearGroup.scalar (Fin 3) t, 1) ∈ (rankTwo (K := K)).auxProj.range :=
    h ▸ Subgroup.mem_top _
  rw [GGPData.range_auxProj] at hmem
  have h1 := mem_glMirabolic_iff.1 hmem.1 (Fin.last _)
  rw [ite_eq_left rfl] at h1
  exact ht (Units.ext ((diagonal_apply_eq (fun _ : Fin 3 => (t : K)) (Fin.last 2)).symm.trans h1))

/-- **The kernel `U^♮` of `auxProj`** is not trivial: it contains `1 + z₂ z₁`. -/
theorem rankTwo_ker_auxProj_ne_bot : (rankTwo (K := K)).auxProj.ker ≠ ⊥ := by
  let d := rankTwo (K := K)
  have hF := d.isHypFrame_flag
  have hp : polar d.QV (d.flagE (0 : Fin 2)) (d.flagE (1 : Fin 2)) = 0 := hF.polar_ee _ _
  have hp1 : 1 + polar d.QV (d.flagE (0 : Fin 2)) (d.flagE (1 : Fin 2)) ≠ 0 := by
    rw [hp, add_zero]; exact one_ne_zero
  let y : GSpin d.QV :=
    dyadGSpin (hF.apply_e_eq_zero (0 : Fin 2)) (hF.apply_e_eq_zero (1 : Fin 2)) hp1
  have hA := d.isHypFrame_aux
  have hmem (k : Fin 3) : d.auxE k ∈ Submodule.span K (Set.range d.auxE) :=
    Submodule.subset_span ⟨k, rfl⟩
  have hp2 : 1 + polar d.auxData.QV (d.auxE (0 : Fin 3)) (d.auxE (1 : Fin 3)) ≠ 0 := by
    rw [show polar d.auxData.QV (d.auxE (0 : Fin 3)) (d.auxE (1 : Fin 3)) = 0 from
      hA.polar_ee _ _, add_zero]
    exact one_ne_zero
  have hU := dyadGSpin_mem_flagUnip hA.stepFlag_len hA.stepFlag_top hA (hmem 0) (hmem 1) hp2
  have hy : d.auxMap y ∈ flagUnip hA.stepFlag := by
    convert hU using 1
    refine Subtype.ext (Units.ext ?_)
    rw [coe_dyadGSpin, GGPData.auxMap, GSpin.coe_map, coe_dyadGSpin, map_add, map_one, map_mul,
      map_apply_ι, map_apply_ι]
    congr 3
    · exact (d.auxE_castSucc_eq (0 : Fin 2)).symm
    · exact (d.auxE_castSucc_eq (1 : Fin 2)).symm
  intro h
  have hker : (⟨y, hy.1⟩ : ↥d.auxStab) ∈ d.auxProj.ker := d.auxProj_eq_one_iff.2 hy
  have hy1 : y = 1 := congrArg Subtype.val ((Subgroup.eq_bot_iff_forall _).1 h _ hker)
  -- `1 + z₂ z₁` moves the vector dual to `z₁` by `z₂`
  have hv : specP d.QV y (d.flagF (1 : Fin 2)) = d.flagF (1 : Fin 2) + d.flagE (0 : Fin 2) := by
    rw [specP_dyadGSpin, show polar d.QV (d.flagE (1 : Fin 2)) (d.flagF (1 : Fin 2)) = 1 from
      hF.polar_ef_self _, show polar d.QV (d.flagE (0 : Fin 2)) (d.flagF (1 : Fin 2)) = 0 from
      (hF.polar_ef _ _).trans (ite_eq_right (zero_ne_one (α := Fin 2)))]
    simp
  rw [hy1, map_one] at hv
  exact hF.linearIndependent_e.ne_zero (0 : Fin 2) (left_eq_add.1 hv)

/-- **`λ̃` on `H̃`** takes every value `c`: by `lam_eq_sum_auxProj` on an element over
`1 + c E₀₁ ∈ N_{Z'}`. -/
theorem rankTwo_lam_surjective (c : K) :
    ∃ h : ↥(rankTwo (K := K)).H, (rankTwo (K := K)).lam h = c := by
  let d := rankTwo (K := K)
  have hN : transvection₀₁ c ∈ TauCeti.upperUnitriangularGroup (Fin 3) K := by
    refine TauCeti.UpperUnitriangularGroup.mem_iff.2 ((isUpperUnitriangular_def _).2
      ⟨fun i j hij => ?_, fun i => ?_⟩) <;> rw [coe_transvection₀₁]
    · revert hij; fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> simp
  have hP : transvection₀₁ c ∈ glMirabolic 2 K := mem_glMirabolic_iff.2 fun j => by
    rw [coe_transvection₀₁]; fin_cases j <;> simp [Fin.ext_iff]
  obtain ⟨y, hy⟩ := d.exists_auxProj_eq hP 1
  have hs : d.snd (d.pair (1, (y : GSpin d.QV))) = y := d.snd_pair _
  have hst : d.snd (d.pair (1, (y : GSpin d.QV))) ∈ d.auxStab := hs.symm ▸ y.2
  have hpr : d.auxProj ⟨_, hst⟩ = (transvection₀₁ c, 1) := hy ▸ congrArg _ (Subtype.ext hs)
  have hH : d.pair (1, (y : GSpin d.QV)) ∈ d.H := d.mem_H_iff_auxProj.2
    ⟨hst, by rw [hpr]; exact hN, by rw [hpr, d.fst_pair]⟩
  refine ⟨⟨_, hH⟩, (d.lam_eq_sum_auxProj ⟨_, hH⟩ hst).trans ?_⟩
  rw [hpr]
  change ((1 : Kˣ) : K) * ∑ i : Fin 2, (transvection₀₁ c : Matrix (Fin 3) (Fin 3) K) i.castSucc
    i.succ = c
  rw [coe_transvection₀₁, Fin.sum_univ_two]
  simp

/-- **`exists_auxData` on `(V₁, Z')`**: it recovers a datum with `d'.r + 1 = 3`, `d'.ν = −ν₁` and
spaces isometric to `Ṽ` and `V₁`. -/
theorem rankTwo_exists_auxData :
    let d := rankTwo (K := K)
    ∃ d' : GGPData K, Nonempty (d'.QV.IsometryEquiv d.auxData.QW) ∧
      Nonempty (d'.auxData.QV.IsometryEquiv d.auxData.QV) ∧
      d'.ν = -d.auxData.ν ∧ d'.r + 1 = 3 := by
  intro d
  have hu : (d.auxE (Fin.last d.r)).2 ≠ 0 := fun h => by
    have h1 : (d.auxE (Fin.last d.r)).2 0 = 1 := by
      rw [d.auxE_last, GGPData.auxEmb_apply]
      change (0 : Fin 1 → K) 0 + zvec 0 0 0 = 1
      simp [zvec]
    exact one_ne_zero (h1.symm.trans (congrFun h 0))
  obtain ⟨d', φ, Φ, hν, hr, -, -, -⟩ := d.auxData.exists_auxData rfl
    d.isHypFrame_aux.isTotallyIsotropic_span_e (Submodule.subset_span ⟨Fin.last d.r, rfl⟩) hu
  refine ⟨d', ⟨φ⟩, ⟨Φ⟩, hν, ?_⟩
  rw [hr, finrank_span_eq_card d.isHypFrame_aux.linearIndependent_e, Fintype.card_fin]
  rfl

end GSpinGGP.Sanity
