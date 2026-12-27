/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.GLLift
import GSpinGGP.GGP.LeviDiagConj

/-!
# The mirabolic subgroup and the GGP triple of a maximal parabolic subgroup

Let `d` be a GGP datum `(W̃, Ṽ, r, ν)`, `Ṽ = W̃ ⊕ Z`, and let `V₁ = Ṽ ⊕ ⟨z₀'⟩` with
`q(v + t z₀') = q(v) − t² ν`.  Then `(Ṽ, V₁)` is a GGP datum of codimension one (`d.auxData`), and
`Z' = ⟨z_r, …, z₁, z₀ + z₀'⟩` is a totally isotropic subspace of `V₁` of dimension `r + 1`, with
`Z' ∩ Ṽ = ⟨z_r, …, z₁⟩` and `Z'^⊥/Z' = W̃`.  Thesis §9.3 (9.3.10)–(9.3.15) and R. Beuzart-Plessis,
*A local trace formula for the Gan-Gross-Prasad conjecture for unitary groups*, Astérisque 418
(2020), §7.4, intersect the subgroup `GSpin(Ṽ)` of `GSpin(V₁)` with the stabilizer `P` of `Z'` and
recover the triple attached to `d`.

## Main definitions and results

* `GGPData.auxData`, `GGPData.auxEmb`, `GGPData.auxVec`: the datum of codimension one, the embedding
  `Ṽ ⊆ V₁` and the vector `z₀'`; `GGPData.auxE`, `GGPData.auxF`: the frame of `Z'`
  (`GGPData.isHypFrame_aux`); `GGPData.polar_auxEmbW_eq_zero_and_finrank`: `(W̃, Ṽ)` is the Levi
  triple of the parabolic subgroup, with the two factors exchanged.
* `GGPData.auxStab`, `GGPData.auxProj`: the stabilizer of `Z'` in `GSpin(Ṽ)` and its projection to
  `GL(Z') × GSpin(W̃)`.  **The exact sequence**
  `1 → U^♮ → auxStab → P_{Z'} × GSpin(W̃) → 1` (Thesis (9.3.14)), `P_{Z'}` the mirabolic subgroup of
  the `g` acting trivially on `Z'/(Z' ∩ Ṽ)`: `GGPData.range_auxProj`, `GGPData.auxProj_eq_one_iff`.
* `GGPData.map_glLift_eq_glLift`: the lifts of `GL(Z' ∩ Ṽ)` to `GSpin(Ṽ)` and to `GSpin(V₁)` agree.
  On the whole of `P_{Z'}` they agree modulo the unipotent radical
  (`GGPData.exists_auxProj_eq`): `glLift g` itself lies in `GSpin(Ṽ)` only if `g` fixes
  `z₀ + z₀'`.
* `GGPData.mem_H_iff_auxProj`: `H̃` is the preimage of `N_{Z'} × GSpin(W̃)`, `N_{Z'}` the upper
  unitriangular subgroup; `GGPData.lam_eq_sum_auxProj`: the additive character `λ̃` is `ν` times the
  sum of the entries just above the diagonal.

Everything here holds over any field with `2` invertible, so in the non-archimedean, real and
complex cases alike.
-/

noncomputable section

open CliffordAlgebra Module QuadraticMap

namespace GSpinGGP

open LeviAux

namespace GGPData

variable {K : Type*} [Field K] [Invertible (2 : K)] (d : GGPData K)

/-! ## 1. The datum of codimension one -/

/-- **The datum of codimension one** `(Ṽ, V₁)`, `V₁ = Ṽ ⊕ ⟨z₀'⟩`, `q(z₀') = −ν`, attached to
`d = (W̃, Ṽ)`.  Unified: any field with `2` invertible. -/
def auxData : GGPData K where
  m := d.m + (2 * d.r + 1)
  QW := d.QV.comp ((appendEquiv (K := K) d.m (2 * d.r + 1)).symm :
    (Fin (d.m + (2 * d.r + 1)) → K) →ₗ[K] d.V)
  nondeg := isNondeg_of_isometryEquiv (transportIso d.QV (appendEquiv (K := K) d.m (2 * d.r + 1)))
    d.nondeg_QV
  r := 0
  ν := -d.ν

/-- `Ṽ` in the coordinates of `d.auxData`. -/
def auxIso : d.QV.IsometryEquiv d.auxData.QW :=
  transportIso d.QV (appendEquiv d.m (2 * d.r + 1))

/-- The embedding `Ṽ ⊆ V₁`. -/
def auxEmb : d.QV →qᵢ d.auxData.QV :=
  (QuadraticMap.Isometry.inl d.auxData.QW d.auxData.QZ).comp d.auxIso.toIsometry

/-- The vector `z₀'` of `V₁`. -/
def auxVec : d.auxData.V := d.auxData.zV 0

/-- The embedding `W̃ ⊆ V₁`. -/
def auxEmbW : d.QW →qᵢ d.auxData.QV :=
  d.auxEmb.comp (QuadraticMap.Isometry.inl d.QW d.QZ)

theorem auxEmb_apply (v : d.V) : d.auxEmb v = (d.auxIso v, 0) := rfl

theorem auxEmbW_apply (w : Fin d.m → K) : d.auxEmbW w = d.auxEmb (w, 0) := rfl

theorem polar_auxEmb (x y : d.V) :
    polar d.auxData.QV (d.auxEmb x) (d.auxEmb y) = polar d.QV x y :=
  polar_isometry d.auxEmb x y

theorem polar_auxEmb_auxVec (x : d.V) : polar d.auxData.QV (d.auxEmb x) d.auxVec = 0 := by
  rw [auxEmb_apply, auxVec, zV, polar_eq_two_mul_bform]
  simp

theorem polar_auxVec_auxVec : polar d.auxData.QV d.auxVec d.auxVec = -(2 * (d.ν : K)) := by
  rw [auxVec, polar_eq_two_mul_bform, bform_QV_zV,
    bform_splitOddForm_zvec _ _ (by simp) (by simp)]
  simp [auxData]

theorem polar_QV_zV {k l : ℤ} (hk : |k| ≤ d.r) (hl : |l| ≤ d.r) :
    polar d.QV (d.zV k) (d.zV l) = if k + l = 0 then 2 * (d.ν : K) else 0 := by
  rw [polar_eq_two_mul_bform, bform_QV_zV, bform_splitOddForm_zvec _ _ hk hl, mul_ite, mul_zero]

theorem polar_QV_inl_zV (w : Fin d.m → K) (k : ℤ) : polar d.QV (w, 0) (d.zV k) = 0 := by
  rw [polar_eq_two_mul_bform, zV]; simp

/-- `q(v + t z₀') = q(v) − t² ν`. -/
theorem auxData_QV_apply (v : d.V) (t : K) :
    d.auxData.QV (d.auxEmb v + t • d.auxVec) = d.QV v - t ^ 2 * d.ν := by
  have h1 : 2 * d.auxData.QV d.auxVec = -(2 * (d.ν : K)) := by
    rw [← d.polar_auxVec_auxVec, polar_self, nsmul_eq_mul, Nat.cast_ofNat]
  have h2 : d.auxData.QV d.auxVec = -(d.ν : K) :=
    mul_left_cancel₀ (Invertible.ne_zero (2 : K)) (by rw [h1, mul_neg])
  rw [QuadraticMap.map_add (⇑d.auxData.QV), d.auxEmb.map_app, QuadraticMap.map_smul,
    polar_smul_right, polar_auxEmb_auxVec, h2, smul_zero, add_zero, smul_eq_mul]
  ring

/-- **`V₁ = Ṽ ⊕ ⟨z₀'⟩`.** -/
theorem exists_eq_auxEmb_add (u : d.auxData.V) : ∃ (v : d.V) (t : K),
    u = d.auxEmb v + t • d.auxVec := by
  refine ⟨d.auxIso.symm u.1, u.2 0, Prod.ext ?_ (funext fun i => ?_)⟩
  · change u.1 = d.auxIso (d.auxIso.symm u.1) + u.2 0 • (0 : Fin _ → K)
    rw [smul_zero, add_zero]
    exact (d.auxIso.toLinearEquiv.apply_symm_apply u.1).symm
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    change u.2 0 = 0 + u.2 0 * zvec 0 0 0
    simp [zvec]

/-! ## 2. The frame of `Z'` -/

/-- **The basis `z_r, …, z₁, z₀ + z₀'` of `Z'`.** -/
def auxE (k : Fin (d.r + 1)) : d.auxData.V :=
  d.auxEmb (d.zV ((d.r : ℤ) - (k : ℕ))) + if k = Fin.last d.r then d.auxVec else 0

/-- The dual basis `(2ν)⁻¹ z_{−r}, …, (2ν)⁻¹ z_{−1}, (4ν)⁻¹ (z₀ − z₀')`. -/
def auxF (k : Fin (d.r + 1)) : d.auxData.V :=
  if k = Fin.last d.r then (4 * (d.ν : K))⁻¹ • (d.auxEmb (d.zV 0) - d.auxVec)
  else (2 * (d.ν : K))⁻¹ • d.auxEmb (d.zV ((k : ℕ) - (d.r : ℤ)))

theorem auxE_castSucc (k : Fin d.r) :
    d.auxE k.castSucc = d.auxEmb (d.zV ((d.r : ℤ) - (k : ℕ))) := by
  rw [auxE, ite_eq_right (Fin.castSucc_lt_last k).ne, add_zero]; rfl

theorem auxE_last : d.auxE (Fin.last d.r) = d.auxEmb (d.zV 0) + d.auxVec := by
  rw [auxE, ite_eq_left rfl, Fin.val_last, sub_self]

theorem auxF_castSucc (k : Fin d.r) :
    d.auxF k.castSucc = (2 * (d.ν : K))⁻¹ • d.auxEmb (d.zV ((k : ℕ) - (d.r : ℤ))) := by
  rw [auxF, ite_eq_right (Fin.castSucc_lt_last k).ne]; rfl

theorem auxF_last : d.auxF (Fin.last d.r) =
    (4 * (d.ν : K))⁻¹ • (d.auxEmb (d.zV 0) - d.auxVec) := by
  rw [auxF, ite_eq_left rfl]

theorem polar_auxE_auxVec (k : Fin (d.r + 1)) : polar d.auxData.QV (d.auxE k) d.auxVec =
    if k = Fin.last d.r then -(2 * (d.ν : K)) else 0 := by
  rw [auxE, polar_add_left, polar_auxEmb_auxVec, zero_add]
  split_ifs
  · exact d.polar_auxVec_auxVec
  · simp

/-- The polar relations of the two families `auxE`, `auxF`. -/
private theorem polar_aux :
    (∀ k l, polar d.auxData.QV (d.auxE k) (d.auxE l) = 0) ∧
    (∀ k l, polar d.auxData.QV (d.auxF k) (d.auxF l) = 0) ∧
    ∀ k l, polar d.auxData.QV (d.auxE k) (d.auxF l) = if k = l then 1 else 0 := by
  have hν : (d.ν : K) ≠ 0 := d.ν.ne_zero
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hz : ∀ {k l : ℤ}, |k| ≤ (d.r : ℤ) → |l| ≤ (d.r : ℤ) → polar d.auxData.QV (d.auxEmb (d.zV k))
      (d.auxEmb (d.zV l)) = if k + l = 0 then 2 * (d.ν : K) else 0 := fun hk hl => by
    rw [polar_auxEmb, d.polar_QV_zV hk hl]
  have hv : ∀ x : d.V, polar d.auxData.QV d.auxVec (d.auxEmb x) = 0 := fun x => by
    rw [polar_comm, polar_auxEmb_auxVec]
  have h0 : |(0 : ℤ)| ≤ d.r := by simp
  have ha : ∀ k : Fin d.r, |(d.r : ℤ) - (k : ℕ)| ≤ d.r := fun k => by rw [abs_le]; omega
  have hb : ∀ k : Fin d.r, |((k : ℕ) : ℤ) - (d.r : ℤ)| ≤ d.r := fun k => by rw [abs_le]; omega
  refine ⟨fun k l => ?_, fun k l => ?_, fun k l => ?_⟩
  · -- `polar(eₖ, eₗ) = 0`
    induction k using Fin.lastCases with
    | last =>
      induction l using Fin.lastCases with
      | last =>
        rw [auxE_last]
        simp only [polar_add_left, polar_add_right, hz h0 h0, polar_auxEmb_auxVec, hv,
          polar_auxVec_auxVec]
        simp
      | cast l =>
        rw [auxE_last, auxE_castSucc, polar_add_left, hz h0 (ha l), hv, ite_eq_right (by omega),
          add_zero]
    | cast k =>
      induction l using Fin.lastCases with
      | last =>
        rw [auxE_last, auxE_castSucc, polar_add_right, hz (ha k) h0, polar_auxEmb_auxVec,
          ite_eq_right (by omega), add_zero]
      | cast l => rw [auxE_castSucc, auxE_castSucc, hz (ha k) (ha l), ite_eq_right (by omega)]
  · -- `polar(fₖ, fₗ) = 0`
    induction k using Fin.lastCases with
    | last =>
      induction l using Fin.lastCases with
      | last =>
        rw [auxF_last]
        simp only [polar_smul_left, polar_smul_right, polar_sub_left, polar_sub_right, hz h0 h0,
          polar_auxEmb_auxVec, hv, polar_auxVec_auxVec]
        simp
      | cast l =>
        rw [auxF_last, auxF_castSucc, polar_smul_left, polar_smul_right, polar_sub_left,
          hz h0 (hb l), hv, ite_eq_right (by omega), sub_zero, smul_zero, smul_zero]
    | cast k =>
      induction l using Fin.lastCases with
      | last =>
        rw [auxF_last, auxF_castSucc, polar_smul_left, polar_smul_right, polar_sub_right,
          hz (hb k) h0, polar_auxEmb_auxVec, ite_eq_right (by omega), sub_zero, smul_zero,
          smul_zero]
      | cast l =>
        rw [auxF_castSucc, auxF_castSucc, polar_smul_left, polar_smul_right, hz (hb k) (hb l),
          ite_eq_right (by omega), smul_zero, smul_zero]
  · -- `polar(eₖ, fₗ) = δₖₗ`
    induction k using Fin.lastCases with
    | last =>
      induction l using Fin.lastCases with
      | last =>
        rw [auxE_last, auxF_last, ite_eq_left rfl]
        simp only [polar_smul_right, polar_sub_right, polar_add_left, hz h0 h0,
          polar_auxEmb_auxVec, hv, polar_auxVec_auxVec]
        simp only [add_zero, ite_true, zero_add, sub_neg_eq_add, smul_eq_mul]
        field_simp
        norm_num
      | cast l =>
        rw [auxE_last, auxF_castSucc, polar_smul_right, polar_add_left, hz h0 (hb l), hv,
          ite_eq_right (by omega), ite_eq_right (Fin.castSucc_lt_last l).ne', add_zero, smul_zero]
    | cast k =>
      induction l using Fin.lastCases with
      | last =>
        rw [auxE_castSucc, auxF_last, polar_smul_right, polar_sub_right, hz (ha k) h0,
          polar_auxEmb_auxVec, ite_eq_right (by omega),
          ite_eq_right (Fin.castSucc_lt_last k).ne, sub_zero, smul_zero]
      | cast l =>
        rw [auxE_castSucc, auxF_castSucc, polar_smul_right, hz (ha k) (hb l)]
        by_cases hkl : k = l
        · subst hkl
          rw [ite_eq_left (by ring), ite_eq_left rfl, smul_eq_mul,
            inv_mul_cancel₀ (mul_ne_zero h2 hν)]
        · have hkl' : (k : ℕ) ≠ l := fun h => hkl (Fin.ext h)
          rw [ite_eq_right (by omega), ite_eq_right fun h => hkl (Fin.castSucc_injective _ h),
            smul_zero]

/-- **`Z'` with its frame**: `e = (z_r, …, z₁, z₀ + z₀')` and its dual basis form a hyperbolic
frame of `V₁` with orthogonal complement `W̃`.  Unified: any field with `2` invertible. -/
theorem isHypFrame_aux : IsHypFrame d.auxData.QV (LinearMap.range d.auxEmbW.toLinearMap)
    d.auxE d.auxF := by
  obtain ⟨hee, hff, hef⟩ := d.polar_aux
  -- the complement of the frame contains `W̃`, and has the same dimension
  have hO := isHypFrame_orthFrame hee hff hef
  have hW : LinearMap.range d.auxEmbW.toLinearMap = orthFrame d.auxData.QV d.auxE d.auxF := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨w, rfl⟩
      change d.auxEmbW w ∈ _
      have hw : ∀ k, polar d.auxData.QV (d.auxEmb (w, 0)) (d.auxEmb (d.zV k)) = 0 := fun k => by
        rw [polar_auxEmb, polar_QV_inl_zV]
      refine mem_orthFrame.2 fun k => ?_
      rw [auxEmbW_apply]
      induction k using Fin.lastCases with
      | last =>
        rw [auxE_last, auxF_last, polar_add_right, polar_smul_right, polar_sub_right, hw,
          polar_auxEmb_auxVec, add_zero, sub_zero, smul_zero]
        exact ⟨rfl, rfl⟩
      | cast k =>
        rw [auxE_castSucc, auxF_castSucc, polar_smul_right, hw, hw, smul_zero]
        exact ⟨rfl, rfl⟩
    · have h := hO.finrank_add
      rw [LinearMap.finrank_range_of_inj (injective_of_isNondeg d.auxEmbW d.nondeg),
        finrank_fin_fun]
      rw [finrank_prod, finrank_fin_fun, finrank_fin_fun] at h
      change _ + 2 * (d.r + 1) = d.m + (2 * d.r + 1) + (2 * 0 + 1) at h
      omega
  rw [hW]
  exact hO

/-- **`(W̃, Ṽ)` is the Levi triple of `(Ṽ, V₁)` for the flags `0` and `0 ⊂ Z'`, with the two
factors exchanged**: `Ṽ` is all of the small space of `d.auxData`, and `W̃` embeds in `V₁`
orthogonally to `Z'`, in the dimension of `Z'^⊥/Z'`.  Unified in the non-archimedean, real and
complex cases. -/
theorem polar_auxEmbW_eq_zero_and_finrank :
    (∀ w, ∀ z ∈ d.isHypFrame_aux.stepFlag.top, polar d.auxData.QV (d.auxEmbW w) z = 0) ∧
      d.m + 2 * finrank K ↥d.isHypFrame_aux.stepFlag.top =
        d.auxData.m + 2 * d.auxData.r + 1 := by
  rw [d.isHypFrame_aux.stepFlag_top]
  refine ⟨fun w z hz => ?_, ?_⟩
  · refine (Submodule.span_le (p := LinearMap.ker (polarBilin d.auxData.QV (d.auxEmbW w)))).2 ?_ hz
    rintro _ ⟨k, rfl⟩
    exact d.isHypFrame_aux.polar_map_e w k
  · rw [finrank_span_eq_card d.isHypFrame_aux.linearIndependent_e, Fintype.card_fin]
    change d.m + 2 * (d.r + 1) = d.m + (2 * d.r + 1) + 2 * 0 + 1
    omega

/-- `z₀ + z₀'` is the only vector of the basis of `Z'` not in `Ṽ`: for `v = Σ aᵢ eᵢ ∈ Z'`, the
coefficient `a_r` is `−(2ν)⁻¹ polar(v, z₀')`. -/
theorem polar_sum_auxE_auxVec (a : Fin (d.r + 1) → K) :
    polar d.auxData.QV (∑ i, a i • d.auxE i) d.auxVec = -(2 * (d.ν : K)) * a (Fin.last d.r) := by
  rw [polar_comm, ← polarBilin_apply_apply, map_sum, Finset.sum_eq_single (Fin.last d.r)]
  · rw [map_smul, polarBilin_apply_apply, polar_comm, polar_auxE_auxVec, ite_eq_left rfl,
      smul_eq_mul, mul_comm]
  · intro i _ hi
    rw [map_smul, polarBilin_apply_apply, polar_comm, polar_auxE_auxVec, ite_eq_right hi, smul_zero]
  · simp

/-- `v ∈ V₁` orthogonal to `Ṽ` is a multiple of `z₀'`. -/
theorem exists_eq_smul_auxVec {u : d.auxData.V}
    (hu : ∀ x, polar d.auxData.QV (d.auxEmb x) u = 0) : ∃ t : K, u = t • d.auxVec := by
  obtain ⟨v, t, rfl⟩ := d.exists_eq_auxEmb_add u
  refine ⟨t, ?_⟩
  suffices h : v = 0 by rw [h, map_zero, zero_add]
  refine (isNondeg_iff d.QV).1 d.nondeg_QV v fun x => ?_
  have h := hu x
  rw [polar_add_right, polar_smul_right, polar_auxEmb_auxVec, smul_zero, add_zero, polar_auxEmb,
    polar_eq_two_mul_bform] at h
  rw [bform_comm]
  exact (mul_eq_zero.1 h).resolve_left (Invertible.ne_zero 2)

/-! ## 3. The stabilizer of `Z'` in `GSpin(Ṽ)` and the exact sequence -/

/-- `GSpin(Ṽ) ⊆ GSpin(V₁)`. -/
def auxMap : GSpin d.QV →* GSpin d.auxData.QV := GSpin.map d.auxEmb d.nondeg_QV

theorem specP_auxMap_auxEmb (y : GSpin d.QV) (v : d.V) :
    specP d.auxData.QV (d.auxMap y) (d.auxEmb v) = d.auxEmb (specP d.QV y v) :=
  specP_map_apply d.auxEmb d.nondeg_QV y v

theorem specP_auxMap_auxVec (y : GSpin d.QV) :
    specP d.auxData.QV (d.auxMap y) d.auxVec = d.auxVec :=
  specP_map_apply_of_orth d.auxEmb d.nondeg_QV y d.polar_auxEmb_auxVec

/-- `GSpin(Ṽ)` is the stabilizer of `z₀'` in `GSpin(V₁)`. -/
theorem mem_range_auxMap_iff {s : GSpin d.auxData.QV} :
    s ∈ d.auxMap.range ↔ specP d.auxData.QV s d.auxVec = d.auxVec := by
  refine ⟨by rintro ⟨y, rfl⟩; exact d.specP_auxMap_auxVec y, fun hs => ?_⟩
  refine mem_range_map_of_fixes_orth d.auxData.nondeg_QV d.auxEmb d.nondeg_QV fun u hu => ?_
  obtain ⟨t, rfl⟩ := d.exists_eq_smul_auxVec hu
  rw [map_smul, hs]

/-- **The stabilizer of `Z'` in `GSpin(Ṽ)`**, the group `H_{Q̄}` of Thesis (9.3.14). -/
def auxStab : Subgroup (GSpin d.QV) := (flagStab d.isHypFrame_aux.stepFlag).comap d.auxMap

/-- **The projection of `auxStab` to `GL(Z') × GSpin(W̃)`**, through the Levi quotient of the
stabilizer of `Z'` in `GSpin(V₁)`.  Unified: any field with `2` invertible. -/
def auxProj : ↥d.auxStab →* GL (Fin (d.r + 1)) K × GSpin d.QW :=
  (flagProj d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux d.isHypFrame_aux.stepFlag_len
    d.isHypFrame_aux.stepFlag_top).comp
      ((d.auxMap.comp d.auxStab.subtype).codRestrict _ fun y => y.property)

theorem auxProj_apply (y : ↥d.auxStab) :
    d.auxProj y = flagProj d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux
      d.isHypFrame_aux.stepFlag_len d.isHypFrame_aux.stepFlag_top ⟨d.auxMap y, y.property⟩ := rfl

/-- `auxProj y = (g, h)` iff `y ∈ glLift(g) h N`, with `N` the unipotent radical of the stabilizer
of `Z'` in `GSpin(V₁)`. -/
theorem auxProj_eq_iff {y : ↥d.auxStab} {x : GL (Fin (d.r + 1)) K × GSpin d.QW} :
    d.auxProj y = x ↔ (glLeviHom d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux x)⁻¹ *
      d.auxMap y ∈ flagUnip d.isHypFrame_aux.stepFlag := by
  rw [auxProj_apply, flagProj_eq_iff]

/-- **Exactness of `1 → U^♮ → auxStab → P_{Z'} × GSpin(W̃) → 1` in the middle**: the kernel `U^♮` is
the intersection of `GSpin(Ṽ)` with the unipotent radical of the stabilizer of `Z'`.
Unified: any field with `2` invertible. -/
theorem auxProj_eq_one_iff {y : ↥d.auxStab} :
    d.auxProj y = 1 ↔ d.auxMap y ∈ flagUnip d.isHypFrame_aux.stepFlag := by
  rw [auxProj_apply, flagProj_eq_one_iff]

/-- `y ∈ auxStab` acts on `Z'` by its component in `GL(Z')`. -/
theorem specP_auxMap_auxE (y : ↥d.auxStab) (k : Fin (d.r + 1)) :
    specP d.auxData.QV (d.auxMap y) (d.auxE k) =
      ∑ i, ((d.auxProj y).1 : Matrix (Fin (d.r + 1)) (Fin (d.r + 1)) K) i k • d.auxE i := by
  rw [auxProj_apply]
  exact specP_e_of_mem_flagStab d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux
    d.isHypFrame_aux.stepFlag_len d.isHypFrame_aux.stepFlag_top ⟨d.auxMap y, y.property⟩ k

/-- The component in `GL(Z')` of an element of `auxStab` is in the mirabolic subgroup: `GSpin(Ṽ)`
fixes `z₀'`, hence the linear form `polar(·, z₀')` on `Z'`, with kernel `Z' ∩ Ṽ`. -/
theorem auxProj_fst_mem (y : ↥d.auxStab) : (d.auxProj y).1 ∈ glMirabolic d.r K := by
  refine mem_glMirabolic_iff.2 fun k => ?_
  have h1 : polar d.auxData.QV (specP d.auxData.QV (d.auxMap y) (d.auxE k)) d.auxVec =
      polar d.auxData.QV (d.auxE k) d.auxVec := by
    conv_lhs => rw [← d.specP_auxMap_auxVec y]
    exact polar_isometry (specPIso (d.auxMap y)).toIsometry _ _
  rw [specP_auxMap_auxE, polar_sum_auxE_auxVec, polar_auxE_auxVec] at h1
  have hν : -(2 * (d.ν : K)) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (Invertible.ne_zero 2) d.ν.ne_zero)
  refine mul_left_cancel₀ hν (h1.trans ?_)
  split_ifs <;> simp

/-- **Surjectivity of `auxStab → P_{Z'} × GSpin(W̃)`.**  For `g ∈ P_{Z'}` the element
`s = glLift(g) h` moves `z₀'` to `z₀' + c/2` with `c = g e_r − e_r ∈ Z' ∩ Ṽ`; the element
`1 + (4ν)⁻¹ c e_r` of the unipotent radical of the stabilizer of `Z'` moves it back.
Unified: any field with `2` invertible. -/
theorem exists_auxProj_eq {g : GL (Fin (d.r + 1)) K} (hg : g ∈ glMirabolic d.r K)
    (h : GSpin d.QW) : ∃ y, d.auxProj y = (g, h) := by
  have hF := d.isHypFrame_aux
  have hQ := d.auxData.nondeg_QV
  have hν : (d.ν : K) ≠ 0 := d.ν.ne_zero
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  set s := glLeviHom hQ d.nondeg hF (g, h) with hs
  set er := d.auxE (Fin.last d.r) with her
  set c := specP d.auxData.QV s er - er with hc
  -- `s z₀' = z₀' + c / 2`
  have hvec : d.auxVec = (2 : K)⁻¹ • er - (2 * (d.ν : K)) • d.auxF (Fin.last d.r) := by
    rw [her, auxE_last, auxF_last, smul_smul,
      show 2 * (d.ν : K) * (4 * (d.ν : K))⁻¹ = (2 : K)⁻¹ by field_simp; norm_num, smul_add,
      smul_sub, add_sub_sub_cancel, ← add_smul, show (2 : K)⁻¹ + (2 : K)⁻¹ = 1 by
        rw [← two_mul, mul_inv_cancel₀ h2], one_smul]
  have hsf : specP d.auxData.QV s (d.auxF (Fin.last d.r)) = d.auxF (Fin.last d.r) := by
    have hrow := mem_glMirabolic_iff.1 ((glMirabolic d.r K).inv_mem hg)
    rw [hs, specP_glLeviHom_f, Finset.sum_eq_single (Fin.last d.r)]
    · rw [hrow, ite_eq_left rfl, one_smul]
    · intro i _ hi; rw [hrow, ite_eq_right hi, zero_smul]
    · simp
  have hsv : specP d.auxData.QV s d.auxVec = d.auxVec + (2 : K)⁻¹ • c := by
    conv_lhs => rw [hvec]
    rw [map_sub, map_smul, map_smul, hsf, hc, smul_sub]
    refine Eq.trans ?_ (congrArg (· + ((2 : K)⁻¹ • specP d.auxData.QV s er - (2 : K)⁻¹ • er))
      hvec.symm)
    abel
  -- `c ∈ Z'` is orthogonal to `z₀'`
  have hZ : ∀ k, d.auxE k ∈ Submodule.span K (Set.range d.auxE) := fun k =>
    Submodule.subset_span ⟨k, rfl⟩
  have hcZ : c ∈ Submodule.span K (Set.range d.auxE) := by
    refine Submodule.sub_mem _ ?_ (hZ _)
    rw [hs, her, specP_glLeviHom_e]
    exact Submodule.sum_smul_mem _ _ fun k _ => hZ k
  have hcv : polar d.auxData.QV c d.auxVec = 0 := by
    rw [hc, polar_sub_left, hs, her, specP_glLeviHom_e, polar_sum_auxE_auxVec,
      polar_auxE_auxVec, ite_eq_left rfl, mem_glMirabolic_iff.1 hg, ite_eq_left rfl, mul_one,
      sub_self]
  have hev : polar d.auxData.QV er d.auxVec = -(2 * (d.ν : K)) := by
    rw [her, polar_auxE_auxVec, ite_eq_left rfl]
  -- the element `T = 1 + (4ν)⁻¹ c e_r`
  have haZ : (4 * (d.ν : K))⁻¹ • c ∈ Submodule.span K (Set.range d.auxE) :=
    Submodule.smul_mem _ _ hcZ
  obtain ⟨T, hTU, hT⟩ := exists_mem_flagUnip_specP_eq hF.stepFlag_len hF.stepFlag_top hF haZ
    (hZ (Fin.last d.r))
  -- `T s` fixes `z₀'`
  have hfix : specP d.auxData.QV (T * s) d.auxVec = d.auxVec := by
    have hTc : specP d.auxData.QV T c = c := by
      rw [hT, hF.polar_eq_zero_of_mem_span_e (hZ _) hcZ, hF.polar_eq_zero_of_mem_span_e haZ hcZ,
        zero_smul, zero_smul, add_zero, sub_zero]
    have hTv : specP d.auxData.QV T d.auxVec = d.auxVec - (2 : K)⁻¹ • c := by
      rw [hT, ← her, hev, polar_smul_left, hcv, smul_zero, zero_smul, sub_zero, smul_smul,
        show -(2 * (d.ν : K)) * (4 * (d.ν : K))⁻¹ = -(2 : K)⁻¹ by field_simp; norm_num,
        neg_smul, sub_eq_add_neg]
    rw [specP_mul_apply, hsv, map_add, map_smul, hTc, hTv, sub_add_cancel]
  obtain ⟨y, hy⟩ := d.mem_range_auxMap_iff.2 hfix
  have hsP := glLeviHom_mem_flagStab hQ d.nondeg hF hF.stepFlag_len hF.stepFlag_top (g, h)
  refine ⟨⟨y, ?_⟩, d.auxProj_eq_iff.2 ?_⟩
  · change d.auxMap y ∈ flagStab hF.stepFlag
    rw [hy]; exact (flagStab _).mul_mem hTU.1 hsP
  · have h := flagUnip_conj ((flagStab hF.stepFlag).inv_mem hsP) hTU
    rw [← hs, inv_inv, mul_assoc, ← hy] at h
    exact h

/-- **The exact sequence `1 → U^♮ → auxStab → P_{Z'} × GSpin(W̃) → 1`** (Thesis (9.3.14)): the image
of `auxStab` in `GL(Z') × GSpin(W̃)` is `P_{Z'} × GSpin(W̃)`, `P_{Z'}` the mirabolic subgroup; the
kernel is described in `auxProj_eq_one_iff`.  Unified: any field with `2` invertible. -/
theorem range_auxProj : d.auxProj.range = (glMirabolic d.r K).prod ⊤ := by
  ext ⟨g, h⟩
  constructor
  · rintro ⟨y, hy⟩
    exact Subgroup.mem_prod.2 ⟨by have := d.auxProj_fst_mem y; rwa [hy] at this, trivial⟩
  · intro hx
    exact d.exists_auxProj_eq (Subgroup.mem_prod.1 hx).1 h

/-! ## 4. The two lifts of `GL(Z' ∩ Ṽ)` -/

/-- The basis `z_r, …, z₁` of `Z' ∩ Ṽ`. -/
def flagE (k : Fin d.r) : d.V := d.zV ((d.r : ℤ) - (k : ℕ))

/-- The dual basis `(2ν)⁻¹ z_{−r}, …, (2ν)⁻¹ z_{−1}`. -/
def flagF (k : Fin d.r) : d.V := (2 * (d.ν : K))⁻¹ • d.zV ((k : ℕ) - (d.r : ℤ))

theorem auxE_castSucc_eq (k : Fin d.r) : d.auxE k.castSucc = d.auxEmb (d.flagE k) :=
  d.auxE_castSucc k

theorem auxF_castSucc_eq (k : Fin d.r) : d.auxF k.castSucc = d.auxEmb (d.flagF k) := by
  rw [auxF_castSucc, flagF, map_smul]

/-- The frame of `Ṽ` given by `z_r, …, z₁`; its complement is `W̃ ⊕ ⟨z₀⟩`. -/
theorem isHypFrame_flag :
    IsHypFrame d.QV (orthFrame d.QV d.flagE d.flagF) d.flagE d.flagF :=
  isHypFrame_orthFrame
    (fun k l => by
      rw [← polar_auxEmb, ← auxE_castSucc_eq, ← auxE_castSucc_eq, d.isHypFrame_aux.polar_ee])
    (fun k l => by
      rw [← polar_auxEmb, ← auxF_castSucc_eq, ← auxF_castSucc_eq, d.isHypFrame_aux.polar_ff])
    fun k l => by
      rw [← polar_auxEmb, ← auxE_castSucc_eq, ← auxF_castSucc_eq, d.isHypFrame_aux.polar_ef]
      simp

theorem zV_zero_mem_orthFrame : d.zV 0 ∈ orthFrame d.QV d.flagE d.flagF := by
  have h : ∀ l : ℤ, |l| ≤ d.r → l ≠ 0 → polar d.QV (d.zV 0) (d.zV l) = 0 := fun l hl h0 => by
    rw [d.polar_QV_zV (by simp) hl, zero_add, ite_eq_right h0]
  refine mem_orthFrame.2 fun k => ⟨h _ (by rw [abs_le]; omega) (by omega), ?_⟩
  rw [flagF, polar_smul_right, h _ (by rw [abs_le]; omega) (by omega), smul_zero]

theorem inl_mem_orthFrame (w : Fin d.m → K) :
    ((w, 0) : d.V) ∈ orthFrame d.QV d.flagE d.flagF := by
  refine mem_orthFrame.2 fun k => ⟨d.polar_QV_inl_zV _ _, ?_⟩
  rw [flagF, polar_smul_right, d.polar_QV_inl_zV, smul_zero]

/-- **The lifts of `GL(Z' ∩ Ṽ)` through `GSpin(Ṽ)` and through `GSpin(V₁)` agree**: for
`A ∈ GL_r(K)` and `B = diag(A, 1)`, the image in `GSpin(V₁)` of the lift of `A` to `GSpin(Ṽ)` is the
lift of `B`.  Unified: any field with `2` invertible. -/
theorem map_glLift_eq_glLift {A : GL (Fin d.r) K} {B : GL (Fin (d.r + 1)) K}
    (hB : ∀ i k : Fin d.r, (B : Matrix (Fin (d.r + 1)) (Fin (d.r + 1)) K) i.castSucc k.castSucc =
      (A : Matrix (Fin d.r) (Fin d.r) K) i k)
    (hrow : ∀ k : Fin d.r,
      (B : Matrix (Fin (d.r + 1)) (Fin (d.r + 1)) K) (Fin.last d.r) k.castSucc = 0)
    (hcol : ∀ i : Fin d.r,
      (B : Matrix (Fin (d.r + 1)) (Fin (d.r + 1)) K) i.castSucc (Fin.last d.r) = 0)
    (hlast : (B : Matrix (Fin (d.r + 1)) (Fin (d.r + 1)) K) (Fin.last d.r) (Fin.last d.r) = 1) :
    d.auxMap (glLift d.nondeg_QV d.isHypFrame_flag A) =
      glLift d.auxData.nondeg_QV d.isHypFrame_aux B := by
  have hz0 := specP_glLift_of_mem d.nondeg_QV d.isHypFrame_flag A d.zV_zero_mem_orthFrame
  refine ((glLift_eq_iff _ _).2 ⟨fun k => ?_, fun k => ?_, ?_, ?_⟩).symm
  · induction k using Fin.lastCases with
    | last =>
      rw [auxE_last, map_add, specP_auxMap_auxVec, specP_auxMap_auxEmb, hz0,
        Fin.sum_univ_castSucc, hlast, one_smul, auxE_last]
      simp only [hcol, zero_smul, Finset.sum_const_zero, zero_add]
    | cast k =>
      rw [auxE_castSucc_eq, specP_auxMap_auxEmb, specP_glLift_e, Fin.sum_univ_castSucc, hrow,
        zero_smul, add_zero, map_sum]
      simp only [hB, map_smul, auxE_castSucc_eq]
  · induction k using Fin.lastCases with
    | last =>
      rw [auxF_last, map_smul, map_sub, specP_auxMap_auxVec, specP_auxMap_auxEmb, hz0, ← auxF_last]
      exact Submodule.subset_span ⟨_, rfl⟩
    | cast k =>
      rw [auxF_castSucc_eq, specP_auxMap_auxEmb, specP_glLift_f, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, ← auxF_castSucc_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rintro _ ⟨w, rfl⟩
    change specP _ _ (d.auxEmb (w, 0)) = d.auxEmb (w, 0)
    rw [specP_auxMap_auxEmb, specP_glLift_of_mem _ _ _ (d.inl_mem_orthFrame w)]
  · obtain ⟨c, hc⟩ := (isGLLift_glLift d.nondeg_QV d.isHypFrame_flag A).exists_eq
    refine ⟨Fin.snoc (fun i => CliffordAlgebra.map d.auxEmb (c i)) 0, ?_⟩
    rw [Fin.sum_univ_castSucc, Fin.snoc_last, mul_zero, add_zero, auxMap, GSpin.coe_map, hc,
      map_add, map_one, map_sum]
    simp only [map_mul, map_apply_ι, Fin.snoc_castSucc, auxE_castSucc_eq]

/-! ## 5. The subgroup `H̃` and the character `λ̃` -/

/-- For `k ≤ r` the first `k` vectors of the basis of `Z'` lie in `Ṽ` and span `⟨z_r, …⟩`. -/
theorem span_auxE_lt (k : Fin (d.r + 1)) : Submodule.span K (d.auxE '' {i | i < k}) =
    (Submodule.span K (Set.range fun l : Fin (k : ℕ) => d.zV ((d.r : ℤ) - (l : ℕ)))).map
      d.auxEmb.toLinearMap := by
  rw [Submodule.map_span, ← Set.range_comp]
  congr 1
  ext v
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hik : (i : ℕ) < k := hi
    refine ⟨⟨i, hik⟩, ?_⟩
    rw [auxE, ite_eq_right (ne_of_lt (lt_of_lt_of_le hi (Fin.le_last k))), add_zero]
    rfl
  · rintro ⟨l, rfl⟩
    have hl : (l : ℕ) < d.r + 1 := by omega
    have hlk : (⟨l, hl⟩ : Fin (d.r + 1)) < k := l.isLt
    refine ⟨⟨l, hl⟩, hlk, ?_⟩
    rw [auxE, ite_eq_right (ne_of_lt (lt_of_lt_of_le hlk (Fin.le_last k))), add_zero]
    rfl

theorem auxEmb_injective : Function.Injective d.auxEmb :=
  injective_of_isNondeg d.auxEmb d.nondeg_QV

/-- `Z' ∩ Ṽ = ⟨z_r, …, z₁⟩`. -/
theorem auxEmb_mem_span_auxE_iff {v : d.V} :
    d.auxEmb v ∈ Submodule.span K (Set.range d.auxE) ↔ v ∈ d.flag.top := by
  have hlast := d.span_auxE_lt (Fin.last d.r)
  have key : d.auxEmb v ∈ Submodule.span K (d.auxE '' {i | i < Fin.last d.r}) ↔
      v ∈ d.flag.top := by
    rw [hlast]
    exact ⟨fun ⟨x, hx, h⟩ => d.auxEmb_injective h ▸ hx, fun h => ⟨v, h, rfl⟩⟩
  rw [← key]
  refine ⟨fun h => ?_, fun h => Submodule.span_mono (Set.image_subset_range _ _) h⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h
  have h0 := d.polar_sum_auxE_auxVec a
  rw [ha, polar_auxEmb_auxVec] at h0
  have ha0 : a (Fin.last d.r) = 0 := (mul_eq_zero.1 h0.symm).resolve_left
    (neg_ne_zero.2 (mul_ne_zero (Invertible.ne_zero 2) d.ν.ne_zero))
  rw [← ha, Fin.sum_univ_castSucc, ha0, zero_smul, add_zero]
  exact Submodule.sum_smul_mem _ _ fun i _ =>
    Submodule.subset_span ⟨_, Fin.castSucc_lt_last i, rfl⟩

/-- `P(y) − 1` on the basis of `Z'`, for `y ∈ GSpin(Ṽ)`. -/
theorem specP_auxMap_auxE_sub (y : GSpin d.QV) (k : Fin (d.r + 1)) :
    specP d.auxData.QV (d.auxMap y) (d.auxE k) - d.auxE k =
      d.auxEmb (specP d.QV y (d.zV ((d.r : ℤ) - (k : ℕ))) - d.zV ((d.r : ℤ) - (k : ℕ))) := by
  have h : specP d.auxData.QV (d.auxMap y) (if k = Fin.last d.r then d.auxVec else 0) =
      if k = Fin.last d.r then d.auxVec else 0 := by
    split_ifs
    · exact d.specP_auxMap_auxVec y
    · exact map_zero _
  rw [auxE, map_add, h, specP_auxMap_auxEmb, map_sub, add_sub_add_right_eq_sub]

/-- **`N` is the intersection of `GSpin(Ṽ)` with the unipotent radical of the full flag of
`Z'`.**  (Unified: any field with `2` invertible.) -/
theorem mem_N_iff_auxMap {n : GSpin d.QV} :
    n ∈ d.N ↔ d.auxMap n ∈ flagUnip d.isHypFrame_aux.fullFlag := by
  constructor
  · intro hn
    refine mem_flagUnip_iff_flagUnipSO.2 ⟨d.isHypFrame_aux.mem_flagUnipSO_fullFlag_iff.2
      ⟨fun k => ?_, ?_⟩, isNilpotent_map_sub_one d.auxEmb d.nondeg_QV n hn.2.2.2⟩
    · rw [specP_auxMap_auxE_sub, span_auxE_lt]
      have h := d.specP_zV_sub_mem (s := d.r - k) (Nat.sub_le _ _) hn
      rw [show d.r - (d.r - (k : ℕ)) = k by omega,
        show ((d.r - (k : ℕ) : ℕ) : ℤ) = (d.r : ℤ) - (k : ℕ) by omega] at h
      exact ⟨_, h, rfl⟩
    · rintro _ ⟨w, rfl⟩
      change specP _ _ (d.auxEmb (w, 0)) - d.auxEmb (w, 0) ∈ _
      rw [specP_auxMap_auxEmb, ← map_sub, auxEmb_mem_span_auxE_iff]
      refine hn.2.2.1 _ ?_
      have h := map_mem_orthogonal_top d.isHypFrame_aux d.isHypFrame_aux.stepFlag_top w
      refine LinearMap.BilinForm.mem_orthogonal_iff.2 fun z hz => ?_
      rw [← bform_isometry d.auxEmb]
      exact LinearMap.BilinForm.mem_orthogonal_iff.1 h _ (d.auxEmb_mem_span_auxE_iff.2 hz)
  · intro hn
    obtain ⟨h1, h2'⟩ := d.isHypFrame_aux.mem_flagUnipSO_fullFlag_iff.1
      (flagUnip_le_flagUnipSO _ hn)
    have hk : ∀ k : Fin (d.r + 1), specP d.QV n (d.zV ((d.r : ℤ) - (k : ℕ))) -
        d.zV ((d.r : ℤ) - (k : ℕ)) ∈ Submodule.span K
          (Set.range fun l : Fin (k : ℕ) => d.zV ((d.r : ℤ) - (l : ℕ))) := fun k => by
      have h := h1 k
      rw [specP_auxMap_auxE_sub, span_auxE_lt] at h
      obtain ⟨x, hx, hxe⟩ := h
      exact d.auxEmb_injective hxe ▸ hx
    have hflag : d.flag = d.isHypFrame_flag.fullFlag := rfl
    refine mem_flagUnip_iff_flagUnipSO.2 ⟨?_, ?_⟩
    · rw [hflag]
      refine d.isHypFrame_flag.mem_flagUnipSO_fullFlag_iff.2 ⟨fun k => ?_, fun v hv => ?_⟩
      · refine Submodule.span_mono ?_ (hk k.castSucc)
        rintro _ ⟨l, rfl⟩
        exact ⟨⟨l, l.isLt.trans k.isLt⟩, l.isLt, rfl⟩
      · -- `v = w + t z₀` with `w ∈ W̃`
        have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
        have hν : (d.ν : K) ≠ 0 := d.ν.ne_zero
        set t := (2 * (d.ν : K))⁻¹ * polar d.QV v (d.zV 0) with ht
        have hv0 := Submodule.sub_mem _ hv (Submodule.smul_mem _ t d.zV_zero_mem_orthFrame)
        have hvz : polar d.QV (v - t • d.zV 0) (d.zV 0) = 0 := by
          rw [polar_sub_left, polar_smul_left, d.polar_QV_zV (by simp) (by simp), add_zero,
            ite_eq_left rfl, smul_eq_mul, ht]
          field_simp
          ring
        have hw : d.auxEmb (v - t • d.zV 0) ∈ LinearMap.range d.auxEmbW.toLinearMap := by
          refine (d.isHypFrame_aux.mem_iff _).2 fun k => ?_
          induction k using Fin.lastCases with
          | last =>
            rw [auxE_last, auxF_last, polar_add_right, polar_smul_right, polar_sub_right,
              polar_auxEmb, polar_auxEmb_auxVec, hvz, add_zero, sub_zero, smul_zero]
            exact ⟨rfl, rfl⟩
          | cast k =>
            rw [auxE_castSucc_eq, auxF_castSucc_eq, polar_auxEmb, polar_auxEmb]
            exact mem_orthFrame.1 hv0 k
        have hw' := h2' _ hw
        rw [specP_auxMap_auxEmb, ← map_sub, auxEmb_mem_span_auxE_iff] at hw'
        have hz := hk (Fin.last d.r)
        rw [Fin.val_last, sub_self] at hz
        have h := add_mem hw' (Submodule.smul_mem _ t hz)
        rwa [show specP d.QV n (v - t • d.zV 0) - (v - t • d.zV 0) +
          t • (specP d.QV n (d.zV 0) - d.zV 0) = specP d.QV n v - v by
            rw [map_sub, map_smul, smul_sub]; abel] at h
    · have h := hn.2.2.2
      rw [auxMap, GSpin.coe_map, ← map_one (CliffordAlgebra.map d.auxEmb), ← map_sub] at h
      exact (IsNilpotent.map_iff (map_injective_of_injective _ d.auxEmb_injective)).1 h

/-- `GSpin(W̃) ⊆ GSpin(Ṽ)` in `GSpin(V₁)`. -/
theorem auxMap_incl (a : GSpin d.QW) : d.auxMap (d.incl a) =
    glLeviHom d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux (1, a) := by
  rw [glLeviHom_apply, map_one, one_mul, auxMap, incl, ← GSpin.map_comp]; rfl

theorem incl_mem_auxStab (a : GSpin d.QW) : d.incl a ∈ d.auxStab := by
  change d.auxMap (d.incl a) ∈ flagStab d.isHypFrame_aux.stepFlag
  rw [auxMap_incl]
  exact glLeviHom_mem_flagStab _ _ _ d.isHypFrame_aux.stepFlag_len d.isHypFrame_aux.stepFlag_top _

theorem auxProj_incl (a : GSpin d.QW) : d.auxProj ⟨d.incl a, d.incl_mem_auxStab a⟩ = (1, a) := by
  rw [auxProj_eq_iff, auxMap_incl, inv_mul_cancel]; exact one_mem _

/-- **`H̃` is the preimage of `N_{Z'} × GSpin(W̃)`** (Thesis §9.3): `(a, y) ∈ GSpin(W̃) × GSpin(Ṽ)`
lies in `H̃` iff `y` stabilizes `Z'`, its component in `GL(Z')` is upper unitriangular in the basis
`z_r, …, z₁, z₀ + z₀'`, and its component in `GSpin(W̃)` is `a`.
Unified: any field with `2` invertible. -/
theorem mem_H_iff_auxProj {g : ↥d.G} : g ∈ d.H ↔ ∃ hy : d.snd g ∈ d.auxStab,
    (d.auxProj ⟨d.snd g, hy⟩).1 ∈ TauCeti.upperUnitriangularGroup (Fin (d.r + 1)) K ∧
      (d.auxProj ⟨d.snd g, hy⟩).2 = d.fst g := by
  have hF := d.isHypFrame_aux
  have hsnd : d.snd g = d.incl (d.fst g) * d.nPart g := (mul_inv_cancel_left _ _).symm
  have hstab : d.snd g ∈ d.auxStab ↔ d.nPart g ∈ d.auxStab := by
    rw [hsnd]; exact Subgroup.mul_mem_cancel_left _ (d.incl_mem_auxStab _)
  have hproj : ∀ (hy : d.snd g ∈ d.auxStab) (hn : d.nPart g ∈ d.auxStab),
      d.auxProj ⟨d.snd g, hy⟩ = (1, d.fst g) * d.auxProj ⟨d.nPart g, hn⟩ := fun hy hn => by
    rw [← d.auxProj_incl (d.fst g), ← map_mul]
    congr 1
    exact Subtype.ext hsnd
  change d.nPart g ∈ d.N ↔ _
  rw [mem_N_iff_auxMap, mem_flagUnip_fullFlag_iff d.auxData.nondeg_QV d.nondeg hF hF.stepFlag_len
    hF.stepFlag_top]
  constructor
  · rintro ⟨hn, h1, h2⟩
    have hn' : d.nPart g ∈ d.auxStab := hn
    refine ⟨hstab.2 hn', ?_⟩
    rw [hproj _ hn', auxProj_apply, Prod.fst_mul, Prod.snd_mul, one_mul, h2, mul_one]
    exact ⟨h1, rfl⟩
  · rintro ⟨hy, h1, h2⟩
    have hn := hstab.1 hy
    rw [hproj hy hn, Prod.fst_mul, one_mul] at h1
    rw [hproj hy hn, Prod.snd_mul, mul_eq_left] at h2
    exact ⟨hn, h1, h2⟩

/-- **The character `λ̃`** on `H̃` is `ν` times the sum of the entries of the component in `GL(Z')`
just above the diagonal, in the basis `z_r, …, z₁, z₀ + z₀'`.
Unified: any field with `2` invertible. -/
theorem lam_eq_sum_auxProj (h : ↥d.H) (hy : d.snd (h : ↥d.G) ∈ d.auxStab) :
    d.lam h = d.ν * ∑ i : Fin d.r, ((d.auxProj ⟨d.snd (h : ↥d.G), hy⟩).1 :
      Matrix (Fin (d.r + 1)) (Fin (d.r + 1)) K) i.castSucc i.succ := by
  have hF := d.isHypFrame_aux
  have hν : (d.ν : K) ≠ 0 := d.ν.ne_zero
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  rw [lam, ← Equiv.sum_comp Fin.revPerm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : ((Fin.revPerm i : Fin d.r) : ℕ) = d.r - (i + 1) := Fin.val_rev i
  -- the entry as a pairing of `P(y) e_{i+1}` with `f_i`
  have hentry := congrArg (fun v => polar d.auxData.QV v (d.auxF i.castSucc))
    (d.specP_auxMap_auxE ⟨d.snd (h : ↥d.G), hy⟩ i.succ)
  have hsum : ∀ a : Fin (d.r + 1) → K, polar d.auxData.QV (∑ l, a l • d.auxE l)
      (d.auxF i.castSucc) = a i.castSucc := fun a => by
    simpa using hF.polar_sum_f a 0 i.castSucc
  have hsplit : specP d.auxData.QV (d.auxMap (d.snd (h : ↥d.G))) (d.auxE i.succ) =
      d.auxE i.succ + d.auxEmb (specP d.QV (d.snd (h : ↥d.G))
        (d.zV ((d.r : ℤ) - ((i.succ : Fin (d.r + 1)) : ℕ))) -
          d.zV ((d.r : ℤ) - ((i.succ : Fin (d.r + 1)) : ℕ))) := by
    rw [← specP_auxMap_auxE_sub, add_sub_cancel]
  have hz : polar d.QV (d.zV ((d.r : ℤ) - ((i.succ : Fin (d.r + 1)) : ℕ)))
      (d.zV ((i : ℕ) - (d.r : ℤ))) = 0 := by
    rw [d.polar_QV_zV (by rw [abs_le, Fin.val_succ]; omega) (by rw [abs_le]; omega),
      ite_eq_right (by rw [Fin.val_succ]; omega)]
  simp only [hsum] at hentry
  rw [← hentry, hsplit, polar_add_left, hF.polar_ef, ite_eq_right (by
    rw [Fin.ext_iff]; simp), zero_add, auxF_castSucc, polar_smul_right, polar_auxEmb,
    polar_sub_left, hz, sub_zero, polar_eq_two_mul_bform, smul_eq_mul]
  -- `GSpin(W̃)` fixes `z_{i − r}`
  have hP : bform d.QV (specP d.QV (d.snd (h : ↥d.G))
      (d.zV ((d.r : ℤ) - ((i.succ : Fin (d.r + 1)) : ℕ)))) (d.zV ((i : ℕ) - (d.r : ℤ))) =
      bform d.QV (specP d.QV (d.nPart h) (d.zV ((d.r : ℤ) - ((i.succ : Fin (d.r + 1)) : ℕ))))
        (d.zV ((i : ℕ) - (d.r : ℤ))) := by
    rw [show d.snd (h : ↥d.G) = d.incl (d.fst h) * d.nPart h from
      (mul_inv_cancel_left _ _).symm, specP_mul_apply]
    conv_lhs => rw [show d.zV ((i : ℕ) - (d.r : ℤ)) = specP d.QV (d.incl (d.fst (h : ↥d.G)))
      (d.zV ((i : ℕ) - (d.r : ℤ))) from (d.specP_incl_inr _ _).symm]
    exact bform_specP _ _ _
  rw [hP, bform_comm, hi, show -((d.r - ((i : ℕ) + 1) : ℕ) : ℤ) - 1 = (i : ℕ) - (d.r : ℤ) by omega,
    show ((d.r - ((i : ℕ) + 1) : ℕ) : ℤ) = (d.r : ℤ) - ((i.succ : Fin (d.r + 1)) : ℕ) by
      rw [Fin.val_succ]; omega]
  field_simp

end GGPData

end GSpinGGP
