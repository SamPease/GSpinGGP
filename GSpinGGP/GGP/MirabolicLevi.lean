/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.MirabolicTriple

/-!
# The Levi decomposition of the stabilizer `H_{Q̄}`

Notation of `GSpinGGP.GGP.MirabolicTriple`: `d = (W̃, Ṽ)`, `r = dim (Z' ∩ Ṽ)`, and `D = d.auxStab`
is the stabilizer of `Z'` in `GSpin(Ṽ)`, the group `H_{Q̄}` of Thesis (9.3.14), with
`D / U^♮ = P_{Z'} × GSpin(W̃)`.

* `glMirabolicCorner : P_{Z'} →* GL_r`, the block of the first `r` rows and columns
  (`eq_leftCornerGL`: `g` is `[[A, y], [0, 1]]` with `A` the corner of `g`).
* `GGPData.auxLeviProj : D →* GL_r × GSpin(W̃)`, with the homomorphic section `GGPData.auxLevi`,
  `(A, h) ↦ glLift A · h`; its kernel is the subgroup of the unipotent radical `N` fixing
  `Z' ∩ Ṽ` pointwise (`GGPData.mem_ker_auxLeviProj_iff`).
* `GGPData.auxH ≤ D`: the preimage of the unitriangular subgroup of `GL_{r+1}`, equal to that of the
  unitriangular subgroup of `GL_r` (`GGPData.auxH_eq`).  The graph `GGPData.auxToG` of the
  projection to `GSpin(W̃)` maps it onto `H̃` (`GGPData.map_auxToG_auxH`).

Everything here holds over any field with `2` invertible, so in the non-archimedean, real and
complex cases alike.
-/

noncomputable section

open CliffordAlgebra Module QuadraticMap TauCeti

namespace GSpinGGP

/-! ## 1. The corner of a matrix of the mirabolic subgroup -/

section Corner

variable {K : Type*} [Field K] {n : ℕ}

theorem glMirabolic_apply_last_castSucc {g : GL (Fin (n + 1)) K} (hg : g ∈ glMirabolic n K)
    (j : Fin n) : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (Fin.last n) j.castSucc = 0 := by
  rw [mem_glMirabolic_iff.1 hg, ite_eq_right (Fin.castSucc_lt_last j).ne]

/-- **The corner** `P_{n+1} →* GL_n`, `[[A, y], [0, 1]] ↦ A`, of the mirabolic subgroup.
Unified: any field. -/
def glMirabolicCorner (n : ℕ) (K : Type*) [Field K] : ↥(glMirabolic n K) →* GL (Fin n) K :=
  MonoidHom.toHomUnits
    { toFun := fun g => ((g : GL (Fin (n + 1)) K) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) K).submatrix Fin.castSucc Fin.castSucc
      map_one' := by ext i j; simp [Matrix.one_apply]
      map_mul' := fun g h => by
        ext i j
        simp [Matrix.mul_apply, Fin.sum_univ_castSucc, glMirabolic_apply_last_castSucc h.2] }

@[simp] theorem glMirabolicCorner_apply (g : ↥(glMirabolic n K)) (i j : Fin n) :
    (glMirabolicCorner n K g : Matrix (Fin n) (Fin n) K) i j =
      ((g : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i.castSucc j.castSucc :=
  rfl

/-- An element of the mirabolic subgroup is `[[A, y], [0, 1]]`, `A` its corner and `y` its last
column.  Unified: any field. -/
theorem eq_leftCornerGL (g : ↥(glMirabolic n K)) :
    (g : GL (Fin (n + 1)) K) = leftCornerGL (glMirabolicCorner n K g) fun i =>
      ((g : GL (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i.castSucc (Fin.last n) :=
    by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    rw [mem_glMirabolic_iff.1 g.2]
    induction j using Fin.lastCases <;> simp [(Fin.castSucc_lt_last _).ne]
  | cast i => induction j using Fin.lastCases <;> simp

theorem leftCornerGL_mem_glMirabolic (A : GL (Fin n) K) (y : Fin n → K) :
    leftCornerGL A y ∈ glMirabolic n K := by
  rw [← SetLike.mem_coe, ← range_uncurry_leftCornerGL]; exact ⟨(A, y), rfl⟩

@[simp] theorem glMirabolicCorner_leftCornerGL (A : GL (Fin n) K) (y : Fin n → K)
    (h : leftCornerGL A y ∈ glMirabolic n K) : glMirabolicCorner n K ⟨leftCornerGL A y, h⟩ = A := by
  ext i j; simp

/-- A matrix of the mirabolic subgroup is upper unitriangular iff its corner is. -/
theorem mem_upperUnitriangularGroup_iff_corner (g : ↥(glMirabolic n K)) :
    (g : GL (Fin (n + 1)) K) ∈ upperUnitriangularGroup (Fin (n + 1)) K ↔
      glMirabolicCorner n K g ∈ upperUnitriangularGroup (Fin n) K := by
  rw [UpperUnitriangularGroup.mem_iff, UpperUnitriangularGroup.mem_iff,
    Matrix.isUpperUnitriangular_def, Matrix.isUpperUnitriangular_def]
  have hl := mem_glMirabolic_iff.1 g.2
  refine ⟨fun h => ⟨fun i j hij => h.1 (i := i.castSucc) (j := j.castSucc) hij,
    fun i => h.2 i.castSucc⟩, fun h => ⟨fun i j hij => ?_, fun i => ?_⟩⟩
  · have hj : j ≠ Fin.last n := (lt_of_lt_of_le hij (Fin.le_last i)).ne
    induction i using Fin.lastCases with
    | last => rw [hl, ite_eq_right hj]
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hj
      | cast j => exact h.1 (i := i) (j := j) hij
  · induction i using Fin.lastCases with
    | last => rw [hl, ite_eq_left rfl]
    | cast i => exact h.2 i

end Corner

namespace GGPData

variable {K : Type*} [Field K] [Invertible (2 : K)] (d : GGPData K)

/-! ## 2. The projection of `H_{Q̄}` to `GL(Z' ∩ Ṽ) × GSpin(W̃)` and its section -/

/-- **The projection `H_{Q̄} → GL(Z' ∩ Ṽ) × GSpin(W̃)`**: `auxProj` followed by the corner
`P_{Z'} → GL_r`.  Unlike `auxProj` it has a homomorphic section, `auxLevi`.
Unified: any field with `2` invertible. -/
def auxLeviProj : ↥d.auxStab →* GL (Fin d.r) K × GSpin d.QW :=
  ((glMirabolicCorner d.r K).comp
    (((MonoidHom.fst _ _).comp d.auxProj).codRestrict _ d.auxProj_fst_mem)).prod
      ((MonoidHom.snd _ _).comp d.auxProj)

theorem auxLeviProj_fst (y : ↥d.auxStab) : (d.auxLeviProj y).1 =
    glMirabolicCorner d.r K ⟨(d.auxProj y).1, d.auxProj_fst_mem y⟩ := rfl

theorem auxLeviProj_snd (y : ↥d.auxStab) : (d.auxLeviProj y).2 = (d.auxProj y).2 := rfl

/-- `glLift A · h` in `GSpin(V₁)`. -/
private theorem auxMap_glLift_mul_incl (A : GL (Fin d.r) K) (h : GSpin d.QW) :
    d.auxMap (glLift d.nondeg_QV d.isHypFrame_flag A * d.incl h) =
      glLeviHom d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux (leftCornerGL A 0, h) := by
  rw [map_mul, map_glLift_eq_glLift, auxMap_incl, glLeviHom_apply, glLeviHom_apply, map_one,
    one_mul]

/-- **The Levi subgroup `GL(Z' ∩ Ṽ) × GSpin(W̃) → H_{Q̄}`**, `(A, h) ↦ glLift A · h`.
Unified: any field with `2` invertible. -/
def auxLevi : GL (Fin d.r) K × GSpin d.QW →* ↥d.auxStab :=
  (MonoidHom.noncommCoprod (glLift d.nondeg_QV d.isHypFrame_flag) d.incl fun A h =>
    GSpin.commute_map_of_specP_eq _ d.nondeg
      (fun w => specP_glLift_of_mem _ _ A (d.inl_mem_orthFrame w)) h).codRestrict _ fun x => by
    change d.auxMap (glLift d.nondeg_QV d.isHypFrame_flag x.1 * d.incl x.2) ∈ flagStab _
    rw [auxMap_glLift_mul_incl]
    exact glLeviHom_mem_flagStab _ _ _ d.isHypFrame_aux.stepFlag_len d.isHypFrame_aux.stepFlag_top _

theorem coe_auxLevi (A : GL (Fin d.r) K) (h : GSpin d.QW) :
    (d.auxLevi (A, h) : GSpin d.QV) = glLift d.nondeg_QV d.isHypFrame_flag A * d.incl h := rfl

theorem auxProj_auxLevi (A : GL (Fin d.r) K) (h : GSpin d.QW) :
    d.auxProj (d.auxLevi (A, h)) = (leftCornerGL A 0, h) := by
  rw [auxProj_eq_iff, coe_auxLevi, auxMap_glLift_mul_incl, inv_mul_cancel]; exact one_mem _

/-- `auxLevi` is a section of `auxLeviProj`.  Unified: any field with `2` invertible. -/
theorem auxLeviProj_auxLevi (x : GL (Fin d.r) K × GSpin d.QW) :
    d.auxLeviProj (d.auxLevi x) = x := by
  obtain ⟨A, h⟩ := x
  have hp := d.auxProj_auxLevi A h
  refine Prod.ext ?_ (congrArg (fun z => z.2) hp :)
  rw [auxLeviProj_fst]
  simp only [hp, glMirabolicCorner_leftCornerGL]

theorem auxLeviProj_surjective : Function.Surjective d.auxLeviProj :=
  fun x => ⟨_, d.auxLeviProj_auxLevi x⟩

/-- `y ∈ H_{Q̄}` acts on `Z' ∩ Ṽ` by its component in `GL(Z' ∩ Ṽ)`. -/
theorem specP_flagE (y : ↥d.auxStab) (k : Fin d.r) : specP d.QV y (d.flagE k) =
    ∑ i, ((d.auxLeviProj y).1 : Matrix (Fin d.r) (Fin d.r) K) i k • d.flagE i := by
  apply d.auxEmb_injective
  rw [← specP_auxMap_auxEmb, ← auxE_castSucc_eq, specP_auxMap_auxE, Fin.sum_univ_castSucc,
    glMirabolic_apply_last_castSucc (d.auxProj_fst_mem y), zero_smul, add_zero, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, auxE_castSucc_eq]; rfl

/-- `y ∈ H_{Q̄}` is in `N` iff its component in `GL(Z')` is upper unitriangular and its component
in `GSpin(W̃)` is `1`. -/
theorem coe_mem_N_iff (y : ↥d.auxStab) : (y : GSpin d.QV) ∈ d.N ↔
    (d.auxProj y).1 ∈ upperUnitriangularGroup (Fin (d.r + 1)) K ∧ (d.auxProj y).2 = 1 := by
  rw [mem_N_iff_auxMap, mem_flagUnip_fullFlag_iff d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux
    d.isHypFrame_aux.stepFlag_len d.isHypFrame_aux.stepFlag_top]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨y.2, h⟩⟩

theorem N_le_auxStab : d.N ≤ d.auxStab := fun n hn => by
  rw [mem_N_iff_auxMap, mem_flagUnip_fullFlag_iff d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux
    d.isHypFrame_aux.stepFlag_len d.isHypFrame_aux.stepFlag_top] at hn
  exact hn.1

/-- **The kernel of `H_{Q̄} → GL(Z' ∩ Ṽ) × GSpin(W̃)`** consists of the elements of `N` fixing
`Z' ∩ Ṽ` pointwise: it is the unipotent radical of the stabilizer of `Z' ∩ Ṽ` in `GSpin(Ṽ)`.
Unified: any field with `2` invertible. -/
theorem mem_ker_auxLeviProj_iff {y : ↥d.auxStab} : y ∈ d.auxLeviProj.ker ↔
    (y : GSpin d.QV) ∈ d.N ∧ ∀ k, specP d.QV y (d.flagE k) = d.flagE k := by
  have h1 : (∀ k, specP d.QV y (d.flagE k) = d.flagE k) ↔ (d.auxLeviProj y).1 = 1 := by
    refine ⟨fun h => eq_of_forall_sum_smul_e_eq d.isHypFrame_flag fun k => ?_, fun h k => ?_⟩
    · rw [← specP_flagE, h]; simp [Matrix.one_apply]
    · rw [specP_flagE, h]; simp [Matrix.one_apply]
  rw [h1, coe_mem_N_iff, mem_upperUnitriangularGroup_iff_corner ⟨_, d.auxProj_fst_mem y⟩,
    ← auxLeviProj_fst, ← auxLeviProj_snd, MonoidHom.mem_ker, Prod.ext_iff]
  exact ⟨fun h => ⟨⟨h.1 ▸ one_mem _, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

/-! ## 3. The subgroup `H̃` inside `H_{Q̄}` -/

/-- **`H̃` in `H_{Q̄}`**: the `y` with upper unitriangular component in `GL(Z')`; `auxToG` maps it
onto `d.H`.  Unified: any field with `2` invertible. -/
def auxH : Subgroup ↥d.auxStab :=
  (upperUnitriangularGroup (Fin (d.r + 1)) K).comap ((MonoidHom.fst _ _).comp d.auxProj)

/-- `H̃` is the preimage of the upper unitriangular subgroup of `GL(Z' ∩ Ṽ)`.
Unified: any field with `2` invertible. -/
theorem auxH_eq : d.auxH = (upperUnitriangularGroup (Fin d.r) K).comap
    ((MonoidHom.fst _ _).comp d.auxLeviProj) :=
  Subgroup.ext fun y => mem_upperUnitriangularGroup_iff_corner ⟨_, d.auxProj_fst_mem y⟩

/-- **The graph** `H_{Q̄} → G̃`, `y ↦ (h, y)`, `h` the component of `y` in `GSpin(W̃)`.
Unified: any field with `2` invertible. -/
def auxToG : ↥d.auxStab →* ↥d.G :=
  d.pair.comp (((MonoidHom.snd _ _).comp d.auxProj).prod d.auxStab.subtype)

theorem auxToG_apply (y : ↥d.auxStab) :
    d.auxToG y = d.pair ((d.auxProj y).2, (y : GSpin d.QV)) := rfl

@[simp] theorem snd_auxToG (y : ↥d.auxStab) : d.snd (d.auxToG y) = y := d.snd_pair _

@[simp] theorem fst_auxToG (y : ↥d.auxStab) : d.fst (d.auxToG y) = (d.auxProj y).2 := d.fst_pair _

theorem auxToG_injective : Function.Injective d.auxToG := fun x y h =>
  Subtype.ext (by rw [← snd_auxToG, h, snd_auxToG])

/-- `auxToG y ∈ H̃` iff `y ∈ auxH`. -/
theorem auxToG_mem_H_iff {y : ↥d.auxStab} : d.auxToG y ∈ d.H ↔ y ∈ d.auxH := by
  have he : ∀ hy : d.snd (d.auxToG y) ∈ d.auxStab, (⟨_, hy⟩ : ↥d.auxStab) = y := fun _ =>
    Subtype.ext (d.snd_auxToG y)
  rw [mem_H_iff_auxProj]
  refine ⟨fun ⟨hy, h, _⟩ => by rwa [he] at h, fun h => ⟨by rw [snd_auxToG]; exact y.2, ?_⟩⟩
  rw [he, fst_auxToG]
  exact ⟨h, rfl⟩

/-- **`auxToG` maps `auxH` onto `H̃`.**  Unified: any field with `2` invertible. -/
theorem map_auxToG_auxH : d.auxH.map d.auxToG = d.H := by
  ext g
  refine ⟨?_, fun hg => ?_⟩
  · rintro ⟨y, hy, rfl⟩; exact d.auxToG_mem_H_iff.2 hy
  · obtain ⟨hy, h1, h2⟩ := d.mem_H_iff_auxProj.1 hg
    refine ⟨⟨d.snd g, hy⟩, h1, ?_⟩
    rw [auxToG_apply, h2]
    exact d.pair_fst_snd g

end GGPData

end GSpinGGP
