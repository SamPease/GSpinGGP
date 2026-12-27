/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GLLift
import GSpinGGP.Foundations.GLMirabolic
import GSpinGGP.GGP.TorusEmbed
import GSpinGGP.GGP.LeviSubgroup

/-!
# The Levi subgroup `GL(Z') × GSpin(Ṽ)` and the projection of its parabolic subgroup

Let `e, f` be a hyperbolic frame of the nondegenerate space `(V, Q)`, `Z' = ⟨eᵢ⟩`, `Z'' = ⟨fᵢ⟩`, and
let the isometric embedding `j : (Ṽ, Q̃) → (V, Q)` have the orthogonal complement of the frame as
image.  Then the stabilizer `P` of `Z'` in `GSpin(V)` has the Levi decomposition
`P = (GL(Z') × GSpin(Ṽ)) ⋉ N` (M. Asgari, *Local L-functions for split spinor groups*, Canad. J.
Math. 54 (2002), §2; Thesis §5.1.2, §9.3).

* `glLeviHom : GL(Z') × GSpin(Ṽ) →* GSpin(V)`, `(g, h) ↦ glLift g · GSpin.map j h`, is injective
  (`glLeviHom_injective`), with image the elements preserving `Z'` and `Z''`
  (`mem_range_glLeviHom_iff`): this is the Levi subgroup `flagLevi b wt` of a splitting with weights
  `1, 0, −1` on `Z', Ṽ, Z''` (`range_glLeviHom_eq_flagLevi`).
* `mem_range_glLeviHom_and_commute_iff`: the elements of that Levi subgroup commuting with `Ṽ`,
  which are the factors of `GGPData.FlagLeviDatum.glPart`, are the products of a `glLift g` and a
  scalar; the two factors are unique (`glLift_mul_scalarGSpin_injective`).
* `flagProj : P →* GL(Z') × GSpin(Ṽ)`, the projection with kernel the unipotent radical `N`
  (`flagProj_eq_one_iff`) and section `glLeviHom` (`flagProj_glLeviHom`), with its description by
  the action on `Z'` and on `Z'^⊥/Z'` (`specP_e_of_mem_flagStab`, `specP_sub_mem_of_mem_flagStab`).
* `IsHypFrame.stepFlag`, `IsHypFrame.fullFlag`: the flag `0 ⊂ Z'` and the full flag of the `eᵢ`;
  the unipotent radical of the full flag is the preimage in `P` of the upper unitriangular subgroup
  of `GL(Z')` (`mem_flagUnip_fullFlag_iff`).

Everything here holds over any field with `2` invertible, so in the non-archimedean, real and
complex cases alike.  The frame may be empty (`n = 0`): then `P = GSpin(V) = GSpin(Ṽ)`.
-/

noncomputable section

open CliffordAlgebra Module QuadraticMap

namespace GSpinGGP

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
variable {Q : QuadraticForm K V} {Q' : QuadraticForm K V'} {j : Q' →qᵢ Q}
variable {n : ℕ} {e f : Fin n → V}

/-! ## 1. The Levi subgroup -/

namespace IsHypFrame

omit [Invertible (2 : K)] [FiniteDimensional K V'] in
theorem polar_map_e (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f) (y : V')
    (i : Fin n) : polar Q (j y) (e i) = 0 := ((hF.mem_iff _).1 ⟨y, rfl⟩ i).1

omit [Invertible (2 : K)] [FiniteDimensional K V'] in
theorem polar_map_f (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f) (y : V')
    (i : Fin n) : polar Q (j y) (f i) = 0 := ((hF.mem_iff _).1 ⟨y, rfl⟩ i).2

omit [FiniteDimensional K V'] in
/-- A vector orthogonal to `Ṽ` is the sum of its frame components. -/
theorem eq_frameSum_of_orth (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f)
    (hQ' : IsNondeg Q') {u : V} (hu : ∀ y, polar Q (j y) u = 0) : u = frameSum Q e f u := by
  obtain ⟨y, hy⟩ := hF.proj_mem u
  change j y = u - frameSum Q e f u at hy
  suffices h : y = 0 by rw [h, map_zero] at hy; exact sub_eq_zero.1 hy.symm
  refine (isNondeg_iff Q').1 hQ' y fun x => ?_
  have h1 : polar Q (j x) (frameSum Q e f u) = 0 := by
    rw [← polarBilin_apply_apply, frameSum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_add, map_smul, map_smul, polarBilin_apply_apply, polarBilin_apply_apply,
      hF.polar_map_e, hF.polar_map_f, smul_zero, smul_zero, add_zero]
  have h2 : polar Q (j x) (j y) = 0 := by rw [hy, polar_sub_right, hu, h1, sub_zero]
  rw [polar_eq_two_mul_bform, bform_isometry] at h2
  rw [bform_comm]
  exact (mul_eq_zero.1 h2).resolve_left (Invertible.ne_zero 2)

/-- `Z'^⊥ = W + Z'`. -/
theorem exists_eq_add_of_mem_orthogonal {W : Submodule K V} (hF : IsHypFrame Q W e f) {v : V}
    (hv : v ∈ (bform Q).orthogonal (Submodule.span K (Set.range e))) :
    ∃ w ∈ W, ∃ z ∈ Submodule.span K (Set.range e), v = w + z := by
  refine ⟨_, hF.proj_mem v, frameSum Q e f v, ?_, (sub_add_cancel _ _).symm⟩
  have hve : ∀ k, polar Q v (e k) = 0 := fun k => by
    rw [polar_comm, polar_eq_two_mul_bform, LinearMap.BilinForm.mem_orthogonal_iff.1 hv _
      (Submodule.subset_span ⟨k, rfl⟩), mul_zero]
  simp only [frameSum, hve, zero_smul, add_zero]
  exact Submodule.sum_smul_mem _ _ fun k _ => Submodule.subset_span ⟨k, rfl⟩

omit [Invertible (2 : K)] in
theorem linearIndependent_e {W : Submodule K V} (hF : IsHypFrame Q W e f) :
    LinearIndependent K e :=
  Fintype.linearIndependent_iff.2 fun a ha i =>
    congrFun (hF.sum_smul_e_injective (a₁ := a) (a₂ := 0) (by simpa using ha)) i

end IsHypFrame

variable [FiniteDimensional K V] (hQ : IsNondeg Q) (hQ' : IsNondeg Q')
  (hF : IsHypFrame Q (LinearMap.range j.toLinearMap) e f)

omit [FiniteDimensional K V'] in
/-- `P(glLift g)` fixes `Ṽ`. -/
theorem specP_glLift_map (g : GL (Fin n) K) (y : V') : specP Q (glLift hQ hF g) (j y) = j y :=
  specP_glLift_of_mem hQ hF g ⟨y, rfl⟩

/-- **The Levi subgroup `GL(Z') × GSpin(Ṽ) → GSpin(V)`**, `(g, h) ↦ glLift g · GSpin.map j h`.
Unified: any field with `2` invertible. -/
def glLeviHom : GL (Fin n) K × GSpin Q' →* GSpin Q :=
  MonoidHom.noncommCoprod (glLift hQ hF) (GSpin.map j hQ') fun g h =>
    GSpin.commute_map_of_specP_eq j hQ' (specP_glLift_map hQ hF g) h

theorem glLeviHom_apply (g : GL (Fin n) K) (h : GSpin Q') :
    glLeviHom hQ hQ' hF (g, h) = glLift hQ hF g * GSpin.map j hQ' h := rfl

theorem specP_glLeviHom_e (g : GL (Fin n) K) (h : GSpin Q') (k : Fin n) :
    specP Q (glLeviHom hQ hQ' hF (g, h)) (e k) =
      ∑ i, (g : Matrix (Fin n) (Fin n) K) i k • e i := by
  rw [glLeviHom_apply, specP_mul_apply, specP_map_apply_of_orth j hQ' h fun y =>
    hF.polar_map_e y k, specP_glLift_e]

theorem specP_glLeviHom_f (g : GL (Fin n) K) (h : GSpin Q') (k : Fin n) :
    specP Q (glLeviHom hQ hQ' hF (g, h)) (f k) =
      ∑ i, ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) k i • f i := by
  rw [glLeviHom_apply, specP_mul_apply, specP_map_apply_of_orth j hQ' h fun y =>
    hF.polar_map_f y k, specP_glLift_f]

theorem specP_glLeviHom_map (g : GL (Fin n) K) (h : GSpin Q') (y : V') :
    specP Q (glLeviHom hQ hQ' hF (g, h)) (j y) = j (specP Q' h y) := by
  rw [glLeviHom_apply, specP_mul_apply, specP_map_apply, specP_glLift_map]

theorem glLeviHom_injective : Function.Injective (glLeviHom hQ hQ' hF) := by
  rintro ⟨g, h⟩ ⟨g', h'⟩ H
  obtain rfl : g = g' := eq_of_forall_sum_smul_e_eq hF fun k => by
    rw [← specP_glLeviHom_e hQ hQ' hF g h, H, specP_glLeviHom_e]
  rw [glLeviHom_apply, glLeviHom_apply, mul_right_inj] at H
  rw [GSpin.map_injective j hQ' H]

include hQ hF in
/-- An element of `GSpin(V)` acting trivially on the frame comes from `GSpin(Ṽ)`. -/
theorem mem_range_map_of_specP_frame_eq {m : GSpin Q} (he : ∀ i, specP Q m (e i) = e i)
    (hf : ∀ i, specP Q m (f i) = f i) : m ∈ (GSpin.map j hQ').range := by
  refine mem_range_map_of_fixes_orth hQ j hQ' fun u hu => ?_
  rw [hF.eq_frameSum_of_orth hQ' hu]
  simp only [IsHypFrame.frameSum, map_sum, map_add, map_smul, he, hf]

omit [FiniteDimensional K V] in
/-- The matrix on `Z'` of an element of `GSpin(V)` preserving `Z'`. -/
theorem exists_gl_of_specP_mem_span {W : Submodule K V} (hF : IsHypFrame Q W e f) {m : GSpin Q}
    (he : ∀ i, specP Q m (e i) ∈ Submodule.span K (Set.range e)) :
    ∃ g : GL (Fin n) K, ∀ k, specP Q m (e k) =
      ∑ i, (g : Matrix (Fin n) (Fin n) K) i k • e i := by
  choose a ha using fun k => (Submodule.mem_span_range_iff_exists_fun K).1 (he k)
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i k => a k i
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hc0 (hF.sum_smul_e_injective ((specP Q m).injective ?_))
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero, map_sum, map_smul,
      ← ha, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_smul, show ∑ k, c k * a k i = (A.mulVec c) i from
      Finset.sum_congr rfl fun k _ => mul_comm _ _, hc, Pi.zero_apply, zero_smul]
  exact ⟨hA.unit, fun k => (ha k).symm⟩

/-- **The image of `GL(Z') × GSpin(Ṽ)`** is the group of the elements of `GSpin(V)` preserving `Z'`
and `Z''`. -/
theorem mem_range_glLeviHom_iff {m : GSpin Q} : m ∈ (glLeviHom hQ hQ' hF).range ↔
    (∀ i, specP Q m (e i) ∈ Submodule.span K (Set.range e)) ∧
      ∀ i, specP Q m (f i) ∈ Submodule.span K (Set.range f) := by
  constructor
  · rintro ⟨⟨g, h⟩, rfl⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [specP_glLeviHom_e]
      exact Submodule.sum_smul_mem _ _ fun k _ => Submodule.subset_span ⟨k, rfl⟩
    · rw [specP_glLeviHom_f]
      exact Submodule.sum_smul_mem _ _ fun k _ => Submodule.subset_span ⟨k, rfl⟩
  · rintro ⟨he, hf⟩
    obtain ⟨g, hg⟩ := exists_gl_of_specP_mem_span hF he
    have hfix : (glLift hQ hF g)⁻¹ * m ∈ (GSpin.map j hQ').range := by
      refine mem_range_map_of_specP_frame_eq hQ hQ' hF (fun i => ?_) fun i => ?_
      · rw [specP_mul_apply, hg, ← specP_glLift_e hQ hF, ← specP_mul_apply, inv_mul_cancel,
          map_one]; rfl
      · have h1 : specP Q m (f i) = specP Q (glLift hQ hF g) (f i) := by
          rw [hF.specP_f_eq hg hf (Matrix.isUnits_det_units g), specP_glLift_f,
            Matrix.coe_units_inv]
        rw [specP_mul_apply, h1, ← specP_mul_apply, inv_mul_cancel, map_one]; rfl
    obtain ⟨h, hh⟩ := hfix
    exact ⟨(g, h), by rw [glLeviHom_apply, hh, mul_inv_cancel_left]⟩

section Splitting

variable {ι : Type*} {b : Basis ι K V} {wt : ι → ℤ}

include hQ hQ' hF in
/-- **`flagLevi = GL(Z') × GSpin(Ṽ)`**: for a basis of `V` with weights `1, 0, −1` spanning `Z'`,
`Ṽ` and `Z''`, the Levi subgroup `flagLevi b wt` is the image of `glLeviHom`.
Unified: any field with `2` invertible. -/
theorem range_glLeviHom_eq_flagLevi (hwt : ∀ i, wt i = 1 ∨ wt i = 0 ∨ wt i = -1)
    (h1 : wtSpan b wt 1 = Submodule.span K (Set.range e))
    (h0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap)
    (h2 : wtSpan b wt (-1) = Submodule.span K (Set.range f)) :
    (glLeviHom hQ hQ' hF).range = flagLevi (Q := Q) b wt := by
  ext m
  constructor
  · rintro ⟨⟨g, h⟩, rfl⟩
    have hm := (mem_range_glLeviHom_iff hQ hQ' hF).1 ⟨(g, h), rfl⟩
    refine mem_flagLevi_iff.2 fun k => isHomog_iff_mem_wtSpan.2 ?_
    have hk : b k ∈ wtSpan b wt (wt k) := basis_mem_wtSpan k
    rcases hwt k with hw | hw | hw
    · rw [hw, h1] at hk ⊢
      exact (Submodule.span_le.2 (Set.range_subset_iff.2 hm.1) :
        _ ≤ (Submodule.span K (Set.range e)).comap (specP Q _ : V →ₗ[K] V)) hk
    · rw [hw, h0] at hk ⊢
      obtain ⟨y, hy⟩ := hk
      rw [← hy]
      exact ⟨_, (specP_glLeviHom_map hQ hQ' hF g h y).symm⟩
    · rw [hw, h2] at hk ⊢
      exact (Submodule.span_le.2 (Set.range_subset_iff.2 hm.2) :
        _ ≤ (Submodule.span K (Set.range f)).comap (specP Q _ : V →ₗ[K] V)) hk
  · intro hm
    have key : ∀ w, ∀ v ∈ wtSpan b wt w, specP Q m v ∈ wtSpan b wt w := fun w v hv => by
      rw [← isHomog_iff_mem_wtSpan, isHomog_iff_wtProj] at hv ⊢
      have := congr($(hm w) v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hv] at this
      exact this.symm
    exact (mem_range_glLeviHom_iff hQ hQ' hF).2
      ⟨fun i => h1 ▸ key 1 _ (h1 ▸ Submodule.subset_span ⟨i, rfl⟩),
        fun i => h2 ▸ key (-1) _ (h2 ▸ Submodule.subset_span ⟨i, rfl⟩)⟩

end Splitting

include hQ' in
/-- **The elements of `GL(Z') × GSpin(Ṽ)` commuting with the vectors of `Ṽ`** are the products
`glLift g · c` with `c` a scalar: the general linear group enlarged by the centre `K^×`.
Unified: any field with `2` invertible. -/
theorem mem_range_glLeviHom_and_commute_iff {m : GSpin Q} :
    (m ∈ (glLeviHom hQ hQ' hF).range ∧
      ∀ y, Commute (ι Q (j y)) ((m : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ↔
      ∃ (g : GL (Fin n) K) (c : Kˣ), m = glLift hQ hF g * scalarGSpin Q c := by
  constructor
  · rintro ⟨⟨⟨g, h⟩, rfl⟩, hc⟩
    have hh : specP Q' h = 1 := LinearEquiv.ext fun y => by
      refine injective_of_isNondeg j hQ' (ι_injective Q ?_)
      rw [← specP_glLeviHom_map hQ hQ' hF g h y, ι_specP, ← (hc y).eq, mul_assoc, Units.mul_inv,
        mul_one]
      rfl
    obtain ⟨c, rfl⟩ : h ∈ (scalarGSpin Q').range := by rw [← ker_specP hQ']; exact hh
    exact ⟨g, c, by rw [glLeviHom_apply, map_scalarGSpin]⟩
  · rintro ⟨g, c, rfl⟩
    refine ⟨⟨(g, scalarGSpin Q' c), by rw [glLeviHom_apply, map_scalarGSpin]⟩, fun y => ?_⟩
    have h := mul_ι_eq_ι_specP_mul (glLift hQ hF g * scalarGSpin Q c) (j y)
    rw [LinearEquiv.coe_toLinearMap, specP_mul_apply, specP_scalarGSpin_eq_one] at h
    exact (h.trans (by
      rw [show (1 : V ≃ₗ[K] V) (j y) = j y from rfl, specP_glLift_map])).symm

/-- The two factors of `glLift g · c` are determined by the product: the lift of `GL(Z')` meets the
scalars trivially. -/
theorem glLift_mul_scalarGSpin_injective {W : Submodule K V} (hF : IsHypFrame Q W e f) :
    Function.Injective fun x : GL (Fin n) K × Kˣ => glLift hQ hF x.1 * scalarGSpin Q x.2 := by
  rintro ⟨g, c⟩ ⟨g', c'⟩ H
  have hP : ∀ (g : GL (Fin n) K) (c : Kˣ) k, specP Q (glLift hQ hF g * scalarGSpin Q c) (e k) =
      ∑ i, (g : Matrix (Fin n) (Fin n) K) i k • e i := fun g c k => by
    rw [specP_mul_apply, specP_scalarGSpin_eq_one, ← specP_glLift_e hQ hF]; rfl
  obtain rfl : g = g' := eq_of_forall_sum_smul_e_eq hF fun k => by
    rw [← hP g c, ← hP g' c']; exact congrArg (fun m => specP Q m (e k)) H
  have hc : scalarGSpin Q c = scalarGSpin Q c' := mul_left_cancel H
  have := congrArg (fun m : GSpin Q => ((m : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) hc
  exact Prod.ext rfl (Units.ext ((algebraMap K (CliffordAlgebra Q)).injective this))

/-! ## 2. The projection of the parabolic subgroup -/

section Proj

variable {FL : IsotropicFlag Q} (hlen : FL.len ≤ 1)
  (htop : FL.top = Submodule.span K (Set.range e))

omit [Invertible (2 : K)] [FiniteDimensional K V] in
include hlen in
theorem IsotropicFlag.sub_eq_bot_or_top (i : Fin (FL.len + 1)) :
    FL.sub i = ⊥ ∨ FL.sub i = FL.top := by
  by_cases hi : i = 0
  · left; rw [hi, FL.sub_zero]
  · right
    rw [IsotropicFlag.top, show i = Fin.last FL.len from Fin.ext (by
      have := i.2
      have h0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp only [Fin.val_last]; omega)]

include hlen htop in
/-- The stabilizer of a flag with one step `Z'` is the stabilizer of `Z'`. -/
theorem mem_flagStab_iff_of_len_le_one {p : GSpin Q} :
    p ∈ flagStab FL ↔ ∀ k, specP Q p (e k) ∈ Submodule.span K (Set.range e) := by
  rw [mem_flagStab_iff]
  constructor
  · intro h k
    rw [← htop]
    exact h _ _ (show e k ∈ FL.top from htop ▸ Submodule.subset_span ⟨k, rfl⟩)
  · intro h i v hv
    rcases IsotropicFlag.sub_eq_bot_or_top hlen i with hi | hi
    · rw [hi, Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]
    · rw [hi, htop] at hv ⊢
      exact (Submodule.span_le.2 (Set.range_subset_iff.2 h) :
        _ ≤ (Submodule.span K (Set.range e)).comap (specP Q p : V →ₗ[K] V)) hv

omit [FiniteDimensional K V] in
include hlen in
/-- An element of the unipotent radical of the stabilizer of `Z'` fixes `Z'` pointwise. -/
theorem specP_eq_self_of_mem_flagUnipSO {u : GSpin Q} (hu : u ∈ flagUnipSO FL) {v : V}
    (hv : v ∈ FL.top) : specP Q u v = v := by
  rcases Nat.eq_zero_or_pos FL.len with h0 | h0
  · have : FL.top = ⊥ := by
      rw [IsotropicFlag.top, show Fin.last FL.len = 0 from Fin.ext h0, FL.sub_zero]
    rw [this, Submodule.mem_bot] at hv
    rw [hv, map_zero]
  · have h := hu.2.1 ⟨0, h0⟩ v (by
      rwa [show (⟨0, h0⟩ : Fin FL.len).succ = Fin.last FL.len from
        Fin.ext (by simp only [Fin.succ_mk, Fin.val_last]; omega)])
    rw [show (⟨0, h0⟩ : Fin FL.len).castSucc = 0 from rfl, FL.sub_zero, Submodule.mem_bot] at h
    exact sub_eq_zero.1 h

include hlen htop in
theorem glLeviHom_mem_flagStab (x : GL (Fin n) K × GSpin Q') :
    glLeviHom hQ hQ' hF x ∈ flagStab FL :=
  (mem_flagStab_iff_of_len_le_one hlen htop).2
    ((mem_range_glLeviHom_iff hQ hQ' hF).1 ⟨x, rfl⟩).1

omit [FiniteDimensional K V] [FiniteDimensional K V'] in
include hF htop in
theorem map_mem_orthogonal_top (y : V') : j y ∈ (bform Q).orthogonal FL.top := by
  refine LinearMap.BilinForm.mem_orthogonal_iff.2 fun v hv => ?_
  rw [htop] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    have h := hF.polar_map_e y i
    rw [polar_comm, polar_eq_two_mul_bform] at h
    exact (mul_eq_zero.1 h).resolve_left (Invertible.ne_zero 2)
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, LinearMap.add_apply, hv, hw, add_zero]
  | smul a v _ hv => rw [map_smul, LinearMap.smul_apply, hv, smul_zero]

omit [FiniteDimensional K V] [FiniteDimensional K V'] in
include hF hQ' htop in
/-- `Ṽ ∩ Z' = 0`. -/
theorem eq_zero_of_map_mem_top {y : V'} (hy : j y ∈ FL.top) : y = 0 := by
  refine (isNondeg_iff Q').1 hQ' y fun x => ?_
  rw [← bform_isometry j]
  exact LinearMap.BilinForm.mem_orthogonal_iff.1 (map_mem_orthogonal_top hF htop x) _ hy

include hlen htop in
/-- The Levi subgroup meets the unipotent radical trivially. -/
theorem eq_one_of_glLeviHom_mem_flagUnip {x : GL (Fin n) K × GSpin Q'}
    (hx : glLeviHom hQ hQ' hF x ∈ flagUnip FL) : x = 1 := by
  obtain ⟨g, h⟩ := x
  have hSO := flagUnip_le_flagUnipSO FL hx
  have he : ∀ k, specP Q (glLeviHom hQ hQ' hF (g, h)) (e k) = e k := fun k =>
    specP_eq_self_of_mem_flagUnipSO hlen hSO (htop ▸ Submodule.subset_span ⟨k, rfl⟩)
  have hg : g = 1 := eq_of_forall_sum_smul_e_eq hF fun k => by
    rw [← specP_glLeviHom_e hQ hQ' hF g h, he]; simp [Matrix.one_apply]
  have hh : specP Q' h = 1 := LinearEquiv.ext fun y => by
    have h1 := hSO.2.2 (j y) (map_mem_orthogonal_top hF htop y)
    rw [specP_glLeviHom_map, ← map_sub] at h1
    exact sub_eq_zero.1 (eq_zero_of_map_mem_top hQ' hF htop h1)
  obtain ⟨c, rfl⟩ : h ∈ (scalarGSpin Q').range := by rw [← ker_specP hQ']; exact hh
  have hn := hx.2.2.2
  rw [hg, glLeviHom_apply, map_scalarGSpin] at hn
  rw [hg, (isGLLift_glLift hQ hF 1).eq_one_of_isNilpotent hF hn, map_one]
  rfl

include hlen htop in
/-- **Levi decomposition** `P = (GL(Z') × GSpin(Ṽ)) N` of the stabilizer of `Z'`. -/
theorem exists_glLeviHom_inv_mul_mem {p : GSpin Q} (hp : p ∈ flagStab FL) :
    ∃ x : GL (Fin n) K × GSpin Q', (glLeviHom hQ hQ' hF x)⁻¹ * p ∈ flagUnip FL := by
  have hdim : finrank K V' + 2 * finrank K FL.top = finrank K V := by
    rw [htop, finrank_span_eq_card hF.linearIndependent_e, Fintype.card_fin, ← hF.finrank_add,
      LinearMap.finrank_range_of_inj (injective_of_isNondeg j hQ')]
  obtain ⟨c, hc, h, u, hu, rfl, hcj⟩ := exists_mul_map_mul_of_mem_flagStab hQ hQ' FL j
    (fun y z hz => by
      rw [polar_comm, polar_eq_two_mul_bform, LinearMap.BilinForm.mem_orthogonal_iff.1
        (map_mem_orthogonal_top hF htop y) z hz, mul_zero]) hdim hp
  obtain ⟨g, hg⟩ := exists_gl_of_specP_mem_span hF
    ((mem_flagStab_iff_of_len_le_one hlen htop).1 hc)
  -- `v = (glLift g)⁻¹ c` acts trivially on `Z'` and on `Ṽ`, so a scalar multiple is in `N`
  set v := (glLift hQ hF g)⁻¹ * c with hv
  have hve : ∀ k, specP Q v (e k) = e k := fun k => by
    rw [hv, specP_mul_apply, hg, ← specP_glLift_e hQ hF, ← specP_mul_apply, inv_mul_cancel,
      map_one]; rfl
  have hvj : ∀ y, specP Q v (j y) = j y := fun y => by
    rw [hv, specP_mul_apply, hcj]
    nth_rw 1 [← specP_glLift_map hQ hF g y]
    rw [← specP_mul_apply, inv_mul_cancel, map_one]; rfl
  have hvt : ∀ z ∈ FL.top, specP Q v z = z := fun z hz => by
    rw [htop] at hz
    exact LinearMap.eqOn_span (f := (specP Q v : V →ₗ[K] V)) (g := LinearMap.id)
      (by rintro _ ⟨k, rfl⟩; exact hve k) hz
  have hvSO : v ∈ flagUnipSO FL := by
    refine ⟨(mem_flagStab_iff_of_len_le_one hlen htop).2 fun k => by
      rw [hve]; exact Submodule.subset_span ⟨k, rfl⟩, fun i z hz => ?_, fun z hz => ?_⟩
    · rw [hvt z (FL.strictMono.monotone (Fin.le_last _) hz), sub_self]; exact zero_mem _
    · -- `Z'^⊥ = Z' ⊕ Ṽ`
      rw [htop] at hz
      obtain ⟨_, ⟨y, rfl⟩, t, ht, rfl⟩ := hF.exists_eq_add_of_mem_orthogonal hz
      change specP Q v (j y + t) - (j y + t) ∈ _
      rw [map_add, hvj, hvt _ (htop ▸ ht), sub_self]; exact zero_mem _
  obtain ⟨a, ha⟩ := exists_mul_scalarGSpin_mem_flagUnip_of_mem_flagUnipSO hQ hvSO
  refine ⟨(g, scalarGSpin Q' a⁻¹ * h), ?_⟩
  have hcen := Subgroup.mem_center_iff.mp (scalarGSpin_mem_center Q a)
  have hstab : (GSpin.map j hQ' h)⁻¹ ∈ flagStab FL := (flagStab FL).inv_mem (by
    have := glLeviHom_mem_flagStab hQ hQ' hF hlen htop (1, h)
    rwa [glLeviHom_apply, map_one, one_mul] at this)
  have heq : (glLeviHom hQ hQ' hF (g, scalarGSpin Q' a⁻¹ * h))⁻¹ * (c * GSpin.map j hQ' h * u) =
      (GSpin.map j hQ' h)⁻¹ * (v * scalarGSpin Q a) * (GSpin.map j hQ' h)⁻¹⁻¹ * u := by
    rw [glLeviHom_apply, map_mul, map_scalarGSpin, map_inv, hv]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [← mul_assoc (scalarGSpin Q a), ← hcen, mul_assoc, ← mul_assoc (scalarGSpin Q a), ← hcen,
      mul_assoc, ← mul_assoc (scalarGSpin Q a) (GSpin.map j hQ' h), ← hcen]
  rw [heq]
  exact (flagUnip FL).mul_mem (flagUnip_conj hstab ha) hu

include hlen htop in
/-- The Levi component of an element of `P` is unique. -/
theorem glLeviHom_inv_mul_mem_unique {p : GSpin Q} {x y : GL (Fin n) K × GSpin Q'}
    (hx : (glLeviHom hQ hQ' hF x)⁻¹ * p ∈ flagUnip FL)
    (hy : (glLeviHom hQ hQ' hF y)⁻¹ * p ∈ flagUnip FL) : x = y := by
  have h := (flagUnip FL).mul_mem hx ((flagUnip FL).inv_mem hy)
  rw [show (glLeviHom hQ hQ' hF x)⁻¹ * p * ((glLeviHom hQ hQ' hF y)⁻¹ * p)⁻¹ =
    glLeviHom hQ hQ' hF (x⁻¹ * y) by rw [map_mul, map_inv]; group] at h
  exact inv_mul_eq_one.1 (eq_one_of_glLeviHom_mem_flagUnip hQ hQ' hF hlen htop h)

omit [Invertible (2 : K)] [FiniteDimensional K V] in
/-- `Z'` is orthogonal to itself. -/
theorem IsHypFrame.polar_eq_zero_of_mem_span_e {W : Submodule K V} (hF : IsHypFrame Q W e f)
    {z w : V} (hz : z ∈ Submodule.span K (Set.range e)) (hw : w ∈ Submodule.span K (Set.range e)) :
    polar Q z w = 0 := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hz
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw
  rw [← polarBilin_apply_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : polar Q (∑ i, a i • e i) (e i) = 0 := by simpa using hF.polar_sum_e a 0 i
  rw [map_smul, polarBilin_apply_apply, h, smul_zero]

include hlen htop in
/-- For `z, w ∈ Z'` the element `1 + z w` lies in the unipotent radical of the stabilizer of
`Z'`. -/
theorem dyadGSpin_mem_flagUnip {W : Submodule K V} (hF : IsHypFrame Q W e f) {z w : V}
    (hz : z ∈ Submodule.span K (Set.range e)) (hw : w ∈ Submodule.span K (Set.range e))
    (hp : 1 + polar Q z w ≠ 0) :
    dyadGSpin (hF.isTotallyIsotropic_span_e z hz) (hF.isTotallyIsotropic_span_e w hw) hp ∈
      flagUnip FL := by
  have ho : ∀ v ∈ (bform Q).orthogonal FL.top, specP Q (dyadGSpin (hF.isTotallyIsotropic_span_e
      z hz) (hF.isTotallyIsotropic_span_e w hw) hp) v = v := fun v hv => by
    have h : ∀ x ∈ Submodule.span K (Set.range e), polar Q x v = 0 := fun x hx => by
      rw [polar_eq_two_mul_bform, LinearMap.BilinForm.mem_orthogonal_iff.1 hv x (htop ▸ hx),
        mul_zero]
    rw [specP_dyadGSpin, h z hz, h w hw, mul_zero, zero_smul, zero_smul, add_zero, sub_zero]
  have hle : FL.top ≤ (bform Q).orthogonal FL.top := fun x hx =>
    LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy => by
      have h := hF.polar_eq_zero_of_mem_span_e (htop ▸ hy) (htop ▸ hx)
      rw [polar_eq_two_mul_bform] at h
      exact (mul_eq_zero.1 h).resolve_left (Invertible.ne_zero 2)
  refine ⟨(mem_flagStab_iff_of_len_le_one hlen htop).2 fun k => ?_, fun i v hv => ?_,
    fun v hv => ?_, 2, ?_⟩
  · have hk : e k ∈ Submodule.span K (Set.range e) := Submodule.subset_span ⟨k, rfl⟩
    rw [ho _ (hle (htop ▸ hk))]; exact hk
  · rw [ho v (hle (FL.strictMono.monotone (Fin.le_last _) hv)), sub_self]; exact zero_mem _
  · rw [ho v hv, sub_self]; exact zero_mem _
  · rw [coe_dyadGSpin, add_sub_cancel_left, pow_two,
      ι_mul_ι_mul_self (hF.isTotallyIsotropic_span_e z hz),
      hF.polar_eq_zero_of_mem_span_e hz hw, zero_smul]

include hlen htop in
/-- For `z, w ∈ Z'` there is an element of the unipotent radical of the stabilizer of `Z'` acting by
`v ↦ v + polar(w, v) z − polar(z, v) w`, namely `1 + z w` (`dyadGSpin_mem_flagUnip`). -/
theorem exists_mem_flagUnip_specP_eq {W : Submodule K V} (hF : IsHypFrame Q W e f) {z w : V}
    (hz : z ∈ Submodule.span K (Set.range e)) (hw : w ∈ Submodule.span K (Set.range e)) :
    ∃ T ∈ flagUnip FL, ∀ v, specP Q T v = v + polar Q w v • z - polar Q z v • w := by
  have h0 := hF.polar_eq_zero_of_mem_span_e hz hw
  have hp : 1 + polar Q z w ≠ 0 := by rw [h0, add_zero]; exact one_ne_zero
  refine ⟨_, dyadGSpin_mem_flagUnip hlen htop hF hz hw hp, fun v => ?_⟩
  rw [specP_dyadGSpin, h0, add_zero, inv_one, one_mul]

/-- **The projection `P → GL(Z') × GSpin(Ṽ)`** of the stabilizer `P` of `Z'` onto its Levi quotient:
`p` goes to the `x` with `p ∈ glLeviHom x · N` (`flagProj_eq_iff`).
Unified: any field with `2` invertible. -/
def flagProj : ↥(flagStab FL) →* GL (Fin n) K × GSpin Q' where
  toFun p := (exists_glLeviHom_inv_mul_mem hQ hQ' hF hlen htop p.2).choose
  map_one' := glLeviHom_inv_mul_mem_unique hQ hQ' hF hlen htop
    (exists_glLeviHom_inv_mul_mem hQ hQ' hF hlen htop (1 : ↥(flagStab FL)).2).choose_spec
    (by simp)
  map_mul' p q := glLeviHom_inv_mul_mem_unique hQ hQ' hF hlen htop
    (exists_glLeviHom_inv_mul_mem hQ hQ' hF hlen htop (p * q).2).choose_spec (by
      have hp := (exists_glLeviHom_inv_mul_mem hQ hQ' hF hlen htop p.2).choose_spec
      have hq := (exists_glLeviHom_inv_mul_mem hQ hQ' hF hlen htop q.2).choose_spec
      set x := (exists_glLeviHom_inv_mul_mem hQ hQ' hF hlen htop p.2).choose
      set y := (exists_glLeviHom_inv_mul_mem hQ hQ' hF hlen htop q.2).choose
      have h := (flagUnip FL).mul_mem (flagUnip_conj ((flagStab FL).inv_mem
        (glLeviHom_mem_flagStab hQ hQ' hF hlen htop y)) hp) hq
      convert h using 1
      rw [map_mul, Subgroup.coe_mul]; group)

theorem flagProj_eq_iff {p : ↥(flagStab FL)} {x : GL (Fin n) K × GSpin Q'} :
    flagProj hQ hQ' hF hlen htop p = x ↔ (glLeviHom hQ hQ' hF x)⁻¹ * p ∈ flagUnip FL :=
  ⟨fun h => h ▸ (exists_glLeviHom_inv_mul_mem hQ hQ' hF hlen htop p.2).choose_spec,
    fun h => glLeviHom_inv_mul_mem_unique hQ hQ' hF hlen htop
      (exists_glLeviHom_inv_mul_mem hQ hQ' hF hlen htop p.2).choose_spec h⟩

/-- **The kernel of `P → GL(Z') × GSpin(Ṽ)` is the unipotent radical `N`.**
(Unified: any field with `2` invertible.) -/
theorem flagProj_eq_one_iff {p : ↥(flagStab FL)} :
    flagProj hQ hQ' hF hlen htop p = 1 ↔ (p : GSpin Q) ∈ flagUnip FL := by
  rw [flagProj_eq_iff, map_one, inv_one, one_mul]

/-- `glLeviHom` is a section of `P → GL(Z') × GSpin(Ṽ)`. -/
theorem flagProj_glLeviHom (x : GL (Fin n) K × GSpin Q') :
    flagProj hQ hQ' hF hlen htop
      ⟨glLeviHom hQ hQ' hF x, glLeviHom_mem_flagStab hQ hQ' hF hlen htop x⟩ = x := by
  rw [flagProj_eq_iff, inv_mul_cancel]; exact one_mem _

/-- `p ∈ P` acts on `Z'` by its component in `GL(Z')`. -/
theorem specP_e_of_mem_flagStab (p : ↥(flagStab FL)) (k : Fin n) :
    specP Q (p : GSpin Q) (e k) =
      ∑ i, ((flagProj hQ hQ' hF hlen htop p).1 : Matrix (Fin n) (Fin n) K) i k • e i := by
  have h := (flagProj_eq_iff hQ hQ' hF hlen htop (p := p)).1 rfl
  set x := flagProj hQ hQ' hF hlen htop p
  rw [← mul_inv_cancel_left (glLeviHom hQ hQ' hF x) (p : GSpin Q), specP_mul_apply,
    specP_eq_self_of_mem_flagUnipSO hlen (flagUnip_le_flagUnipSO FL h)
      (htop ▸ Submodule.subset_span ⟨k, rfl⟩)]
  exact specP_glLeviHom_e hQ hQ' hF x.1 x.2 k

/-- `p ∈ P` acts on `Ṽ = Z'^⊥/Z'` by its component in `GSpin(Ṽ)`. -/
theorem specP_sub_mem_of_mem_flagStab (p : ↥(flagStab FL)) (y : V') :
    specP Q (p : GSpin Q) (j y) - j (specP Q' (flagProj hQ hQ' hF hlen htop p).2 y) ∈
      FL.top := by
  have h := (flagProj_eq_iff hQ hQ' hF hlen htop (p := p)).1 rfl
  set x := flagProj hQ hQ' hF hlen htop p
  have h1 := h.2.2.1 (j y) (map_mem_orthogonal_top hF htop y)
  have h2 := flagStab_mapsTo (glLeviHom_mem_flagStab hQ hQ' hF hlen htop x) _ h1
  rw [map_sub, ← specP_mul_apply, mul_inv_cancel_left] at h2
  rwa [show specP Q (glLeviHom hQ hQ' hF x) (j y) = j (specP Q' x.2 y) from
    specP_glLeviHom_map hQ hQ' hF x.1 x.2 y] at h2

end Proj

/-! ## 3. The flags of a frame and the maximal unipotent subgroup -/

namespace IsHypFrame

variable {W : Submodule K V}

/-- The flag `0 ⊂ Z'` with one step, for a nonempty frame. -/
def stepFlag {e f : Fin (n + 1) → V} (hF : IsHypFrame Q W e f) : IsotropicFlag Q where
  len := 1
  sub := ![⊥, Submodule.span K (Set.range e)]
  sub_zero := rfl
  strictMono := Fin.strictMono_iff_lt_succ.2 fun i => by
    rw [Fin.fin_one_eq_zero i]
    refine bot_lt_iff_ne_bot.2 fun h => hF.linearIndependent_e.ne_zero 0 ?_
    exact (Submodule.mem_bot K).1 (h ▸ Submodule.subset_span ⟨0, rfl⟩)
  isotropic := Fin.forall_fin_two.2
    ⟨fun u hu => by rw [(Submodule.mem_bot K).1 hu, map_zero], fun u hu =>
      hF.isTotallyIsotropic_span_e u hu⟩

omit [FiniteDimensional K V] in
theorem stepFlag_len {e f : Fin (n + 1) → V} (hF : IsHypFrame Q W e f) : hF.stepFlag.len ≤ 1 :=
  le_rfl

omit [FiniteDimensional K V] in
theorem stepFlag_top {e f : Fin (n + 1) → V} (hF : IsHypFrame Q W e f) :
    hF.stepFlag.top = Submodule.span K (Set.range e) := rfl

/-- The full flag `⟨e₀⟩ ⊂ ⟨e₀, e₁⟩ ⊂ ⋯ ⊂ Z'` of a frame. -/
def fullFlag (hF : IsHypFrame Q W e f) : IsotropicFlag Q :=
  .ofFamily e hF.linearIndependent_e hF.isTotallyIsotropic_span_e

omit [FiniteDimensional K V] in
theorem fullFlag_top (hF : IsHypFrame Q W e f) :
    hF.fullFlag.top = Submodule.span K (Set.range e) := IsotropicFlag.ofFamily_top

omit [FiniteDimensional K V] in
theorem fullFlag_sub (hF : IsHypFrame Q W e f) (i : Fin (hF.fullFlag.len + 1)) :
    hF.fullFlag.sub i = Submodule.span K (e '' {k | (k : ℕ) < i}) := by
  change Submodule.span K (Set.range (e ∘ Fin.castLE _)) = _
  congr 1
  ext v
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨Fin.castLE (Fin.is_le i) k, k.isLt, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩

/-- **The unipotent radical of the full flag of a frame, on generators**: `P(u)` is upper
unitriangular on `e₀, e₁, …` and trivial on `Z'^⊥/Z' = W`. -/
theorem mem_flagUnipSO_fullFlag_iff (hF : IsHypFrame Q W e f)
    {u : GSpin Q} : u ∈ flagUnipSO hF.fullFlag ↔
      (∀ k, specP Q u (e k) - e k ∈ Submodule.span K (e '' {i | i < k})) ∧
        ∀ w ∈ W, specP Q u w - w ∈ Submodule.span K (Set.range e) := by
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨fun k => ?_, fun w hw => ?_⟩
    · have h := h1 k (e k) (by
        rw [fullFlag_sub]; exact Submodule.subset_span ⟨k, Nat.lt_succ_self _, rfl⟩)
      rwa [fullFlag_sub] at h
    · rw [← hF.fullFlag_top]
      refine h2 w (LinearMap.BilinForm.mem_orthogonal_iff.2 fun z hz => ?_)
      rw [fullFlag_top] at hz
      refine Submodule.span_induction (p := fun z _ => bform Q z w = 0) ?_ (by simp)
        (fun x y _ _ hx hy => by rw [map_add, LinearMap.add_apply, hx, hy, add_zero])
        (fun c x _ hx => by rw [map_smul, LinearMap.smul_apply, hx, smul_zero]) hz
      rintro _ ⟨i, rfl⟩
      have h := ((hF.mem_iff w).1 hw i).1
      rw [polar_comm, polar_eq_two_mul_bform] at h
      exact (mul_eq_zero.1 h).resolve_left (Invertible.ne_zero 2)
  · rintro ⟨h1, h2⟩
    -- `P(u) − 1` on the span of the first `i + 1` vectors
    have key : ∀ i : ℕ, ∀ v ∈ Submodule.span K (e '' {k | (k : ℕ) < i + 1}),
        specP Q u v - v ∈ Submodule.span K (e '' {k | (k : ℕ) < i}) := fun i v hv => by
      refine Submodule.span_induction (p := fun v _ => specP Q u v - v ∈
        Submodule.span K (e '' {k | (k : ℕ) < i})) ?_ (by simp)
        (fun a b _ _ ha hb => by rw [map_add, add_sub_add_comm]; exact add_mem ha hb)
        (fun c a _ ha => by rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ ha) hv
      rintro _ ⟨k, hk, rfl⟩
      refine Submodule.span_mono (Set.image_mono fun l hl => ?_) (h1 k)
      have hl' : (l : ℕ) < k := hl
      have hk' : (k : ℕ) < i + 1 := hk
      exact show (l : ℕ) < i by omega
    have key' : ∀ i : ℕ, ∀ v ∈ Submodule.span K (e '' {k | (k : ℕ) < i}),
        specP Q u v - v ∈ Submodule.span K (e '' {k | (k : ℕ) < i}) := fun i v hv =>
      key i v (Submodule.span_mono (Set.image_mono fun l hl => Nat.lt_succ_of_lt hl) hv)
    refine ⟨mem_flagStab_iff.2 fun i v hv => ?_, fun i v hv => ?_, fun v hv => ?_⟩
    · rw [fullFlag_sub] at hv ⊢
      simpa using add_mem (key' i v hv) hv
    · rw [fullFlag_sub] at hv ⊢
      exact key i v hv
    · rw [fullFlag_top] at hv ⊢
      obtain ⟨w, hw, z, hz, rfl⟩ := hF.exists_eq_add_of_mem_orthogonal hv
      rw [map_add, add_sub_add_comm]
      have hr : e '' {k | (k : ℕ) < n} = Set.range e := by
        rw [← Set.image_univ]; congr 1; ext k; simp
      exact add_mem (h2 w hw) (hr ▸ key' n z (hr.symm ▸ hz))

end IsHypFrame

section FullFlag

variable {FL : IsotropicFlag Q} (hlen : FL.len ≤ 1)
  (htop : FL.top = Submodule.span K (Set.range e))

omit [FiniteDimensional K V'] in
/-- The lift of an upper unitriangular matrix lies in the unipotent radical of the full flag. -/
theorem glLift_mem_flagUnip_fullFlag {g : GL (Fin n) K}
    (hg : g ∈ TauCeti.upperUnitriangularGroup (Fin n) K) :
    glLift hQ hF g ∈ flagUnip hF.fullFlag := by
  have hg' := (Matrix.isUpperUnitriangular_def _).1 (TauCeti.UpperUnitriangularGroup.mem_iff.1 hg)
  have hSO : glLift hQ hF g ∈ flagUnipSO hF.fullFlag := by
    refine hF.mem_flagUnipSO_fullFlag_iff.2 ⟨fun k => ?_, fun w hw => ?_⟩
    · rw [specP_glLift_e, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hg'.2, one_smul,
        add_sub_cancel_left]
      refine Submodule.sum_mem _ fun i hi => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with h | h
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
      · rw [show (g : Matrix (Fin n) (Fin n) K) i k = 0 from hg'.1 h, zero_smul]
        exact zero_mem _
    · rw [specP_glLift_of_mem hQ hF g hw, sub_self]; exact zero_mem _
  obtain ⟨c, hc⟩ := exists_mul_scalarGSpin_mem_flagUnip_of_mem_flagUnipSO hQ hSO
  rwa [(isGLLift_glLift hQ hF g).eq_one_of_isNilpotent hF hc.2.2.2, map_one, mul_one] at hc

include hlen htop in
/-- **The unipotent radical of the full flag** `⟨e₀⟩ ⊂ ⋯ ⊂ Z'` in terms of the projection
`P → GL(Z') × GSpin(Ṽ)`: it is the preimage of `N_{Z'} × 1`, with `N_{Z'}` the upper unitriangular
subgroup of `GL(Z')`.  Unified: any field with `2` invertible. -/
theorem mem_flagUnip_fullFlag_iff {p : GSpin Q} : p ∈ flagUnip hF.fullFlag ↔
    ∃ hp : p ∈ flagStab FL, (flagProj hQ hQ' hF hlen htop ⟨p, hp⟩).1 ∈
      TauCeti.upperUnitriangularGroup (Fin n) K ∧
        (flagProj hQ hQ' hF hlen htop ⟨p, hp⟩).2 = 1 := by
  -- the unipotent radical of `Z'` lies in that of the full flag
  have hle : flagUnip FL ≤ flagUnip hF.fullFlag := fun u hu => by
    have hSO := flagUnip_le_flagUnipSO FL hu
    refine mem_flagUnip_iff_flagUnipSO.2 ⟨hF.mem_flagUnipSO_fullFlag_iff.2
      ⟨fun k => ?_, ?_⟩, hu.2.2.2⟩
    · rw [specP_eq_self_of_mem_flagUnipSO hlen hSO (htop ▸ Submodule.subset_span ⟨k, rfl⟩),
        sub_self]
      exact zero_mem _
    · rintro _ ⟨y, rfl⟩
      exact htop ▸ hSO.2.2 _ (map_mem_orthogonal_top hF htop y)
  constructor
  · intro hu
    have hSO := hF.mem_flagUnipSO_fullFlag_iff.1 (flagUnip_le_flagUnipSO _ hu)
    have hp : p ∈ flagStab FL := (mem_flagStab_iff_of_len_le_one hlen htop).2 fun k => by
      simpa using add_mem (Submodule.span_mono (Set.image_subset_range _ _) (hSO.1 k))
        (Submodule.subset_span ⟨k, rfl⟩ : e k ∈ Submodule.span K (Set.range e))
    refine ⟨hp, ?_⟩
    have hx := (flagProj_eq_iff hQ hQ' hF hlen htop (p := ⟨p, hp⟩)).1 rfl
    have he := specP_e_of_mem_flagStab hQ hQ' hF hlen htop ⟨p, hp⟩
    set x := flagProj hQ hQ' hF hlen htop ⟨p, hp⟩
    -- the matrix is unitriangular
    have hx1 : x.1 ∈ TauCeti.upperUnitriangularGroup (Fin n) K := by
      have hcoef : ∀ i k, k ≤ i → (x.1 : Matrix (Fin n) (Fin n) K) i k =
          if i = k then 1 else 0 := fun i k hik => by
        have h1 : ∀ v ∈ Submodule.span K (e '' {l | l < k}), polar Q v (f i) = 0 :=
          fun v hv => by
            refine Submodule.span_induction (p := fun v _ => polar Q v (f i) = 0) ?_ (by simp)
              (fun a b _ _ ha hb => by rw [polar_add_left, ha, hb, add_zero])
              (fun c a _ ha => by rw [polar_smul_left, ha, smul_zero]) hv
            rintro _ ⟨l, hl, rfl⟩
            rw [hF.polar_ef, ite_eq_right (lt_of_lt_of_le hl hik).ne]
        have h2 := h1 _ (hSO.1 k)
        have h3 : ∀ a : Fin n → K, polar Q (∑ i, a i • e i) (f i) = a i := fun a => by
          simpa using hF.polar_sum_f a 0 i
        rw [he, polar_sub_left, h3, hF.polar_ef, sub_eq_zero] at h2
        rw [h2]; simp only [eq_comm]
      refine TauCeti.UpperUnitriangularGroup.mem_iff.2 ((Matrix.isUpperUnitriangular_def _).2
        ⟨fun i k hik => ?_, fun i => ?_⟩)
      · rw [hcoef i k (le_of_lt hik)]; exact ite_eq_right (ne_of_gt hik)
      · rw [hcoef i i le_rfl, ite_eq_left rfl]
    refine ⟨hx1, ?_⟩
    -- the component in `GSpin(Ṽ)` is unipotent and acts trivially
    have hh : GSpin.map j hQ' x.2 ∈ flagUnip hF.fullFlag := by
      have h := (flagUnip _).mul_mem ((flagUnip _).inv_mem
        (glLift_mem_flagUnip_fullFlag hQ hF hx1)) ((flagUnip _).mul_mem hu
          ((flagUnip _).inv_mem (hle hx)))
      convert h using 1
      rw [show glLeviHom hQ hQ' hF x = glLift hQ hF x.1 * GSpin.map j hQ' x.2 from rfl]
      group
    have hP : specP Q (GSpin.map j hQ' x.2) = 1 := by
      refine LinearEquiv.toLinearMap_injective (hF.linearMap_ext ?_ (fun i => ?_) fun i => ?_)
      · rintro _ ⟨y, rfl⟩
        have h1 := hh.2.2.1 (j y) (map_mem_orthogonal_top hF hF.fullFlag_top y)
        rw [specP_map_apply, ← map_sub] at h1
        have h2 := eq_zero_of_map_mem_top hQ' hF hF.fullFlag_top h1
        change specP Q (GSpin.map j hQ' x.2) (j y) = j y
        rw [specP_map_apply, sub_eq_zero.1 h2]
      · exact specP_map_apply_of_orth j hQ' _ fun y => hF.polar_map_e y i
      · exact specP_map_apply_of_orth j hQ' _ fun y => hF.polar_map_f y i
    exact GSpin.map_injective j hQ' ((eq_one_of_specP_eq_one hQ hP hh.2.2.2).trans
      (map_one _).symm)
  · rintro ⟨hp, h1, h2⟩
    have hx := (flagProj_eq_iff hQ hQ' hF hlen htop (p := ⟨p, hp⟩)).1 rfl
    set x := flagProj hQ hQ' hF hlen htop ⟨p, hp⟩
    have h := (flagUnip _).mul_mem (glLift_mem_flagUnip_fullFlag hQ hF h1) (hle hx)
    rwa [show glLeviHom hQ hQ' hF x = glLift hQ hF x.1 by
      rw [show glLeviHom hQ hQ' hF x = glLift hQ hF x.1 * GSpin.map j hQ' x.2 from rfl, h2,
        map_one, mul_one], mul_inv_cancel_left] at h

end FullFlag

end GSpinGGP
