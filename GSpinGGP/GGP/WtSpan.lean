/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviLattice
import GSpinGGP.Foundations.Misc
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-!
# Weight spaces of a splitting

For a basis `b` with weights `wt` (a splitting of the weight filtration of an isotropic flag), the
weight spaces `wtSpan b wt w`, the projections `wtProj`, the Levi subgroup `flagLevi`, its split
centre `wtScalar` and the blocks `wtBlock` depend on `(b, wt)` only through the family of weight
spaces, up to relabelling the weights:

* `wtProj_eq_of_wtSpan_eq`, `wtBlock_eq_of_wtSpan_eq`, `flagLevi_eq_of_wtSpan_eq`,
  `wtScalar_le_of_wtSpan_eq`: if every weight space of one splitting is a weight space of the
  other (and conversely), the projections, blocks, Levi subgroups and split centres agree;
* `wtSpan_zero_eq_of_wtSpan_eq`: the weight-`0` spaces then agree (the other weight spaces are
  totally isotropic, a nonzero weight-`0` space is not);
* `wtSpan_reindexUnits`: reindexing and rescaling the basis does not change the weight spaces
  (`IsFlagSplitting.reindexUnits`, `GGP/Cocharacter.lean`).

**Determinant duality** (`det_wtBlock_neg_mul`): `det(P(g)|_{V_{−w}}) · det(P(g)|_{V_w}) = 1` for
`g` in the Levi subgroup: `b` pairs `V_w` with `V_{−w}` perfectly and `P(g)` preserves `b`, so
`aᵀ B c = B` for the blocks `a`, `c` of `P(g)` and the Gram matrix `B` (`transpose_mul_gram_mul`).
Hence `log ‖det(m|_{V_w})‖` is `0` or `± log ‖det(m|_{V_{i+1}})‖` (`log_det_wtBlock_cases`).
-/

noncomputable section

open Module Matrix

namespace GSpinGGP

section WtSpan

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {ι ι' : Type*} {b : Basis ι K V} {wt : ι → ℤ} {b' : Basis ι' K V} {wt' : ι' → ℤ}

theorem basis_mem_wtSpan (j : ι) : b j ∈ wtSpan b wt (wt j) :=
  Submodule.subset_span ⟨j, rfl, rfl⟩

/-- The weight projections on a vector of the weight-`u` space. -/
theorem wtProj_apply_of_mem_wtSpan {u : ℤ} {x : V} (hx : x ∈ wtSpan b wt u) (w : ℤ) :
    wtProj b wt w x = if u = w then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    simp only [Set.mem_ofPred_eq] at hj
    rw [wtProj_basis, hj]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp
  | smul a x _ hx => rw [map_smul, hx]; split_ifs <;> simp

theorem isHomog_of_mem_wtSpan {u : ℤ} {x : V} (hx : x ∈ wtSpan b wt u) : IsHomog b wt x u :=
  (isHomog_iff_wtProj x u).2 (by rw [wtProj_apply_of_mem_wtSpan hx, ite_eq_left rfl])

/-- A vector is homogeneous of weight `u` iff it lies in the weight-`u` space. -/
theorem isHomog_iff_mem_wtSpan {u : ℤ} {x : V} : IsHomog b wt x u ↔ x ∈ wtSpan b wt u :=
  ⟨fun hx => b.mem_span_image.2 fun i hi => by
    by_contra h
    exact (Finsupp.mem_support_iff.1 hi) (hx i h), isHomog_of_mem_wtSpan⟩

/-- The weight projection `wtProj w` takes values in the weight-`w` space. -/
theorem wtProj_mem_wtSpan (b : Basis ι K V) (wt : ι → ℤ) (w : ℤ) (v : V) :
    wtProj b wt w v ∈ wtSpan b wt w :=
  isHomog_iff_mem_wtSpan.1 fun i hi => by rw [repr_wtProj, ite_eq_right hi]

/-- Weight spaces of different weights meet in `0`. -/
theorem disjoint_wtSpan {u v : ℤ} (h : u ≠ v) : Disjoint (wtSpan b wt u) (wtSpan b wt v) :=
  b.linearIndependent.disjoint_span_image (Set.disjoint_left.2 fun _ hu hv => h (hu.symm.trans hv))

theorem wtProj_eq_zero_of_forall_ne {w : ℤ} (h : ∀ j, wt j ≠ w) : wtProj b wt w = 0 :=
  b.ext fun j => by rw [wtProj_basis, ite_eq_right (h j), LinearMap.zero_apply]

theorem exists_wt_eq_of_wtSpan_ne_bot {w : ℤ} (h : wtSpan b wt w ≠ ⊥) : ∃ j, wt j = w := by
  by_contra hne
  push Not at hne
  refine h ?_
  rw [wtSpan, Submodule.span_eq_bot]
  rintro _ ⟨j, hj, rfl⟩
  exact absurd hj (hne j)

/-- **The weight projections depend only on the weight spaces**: if every weight space of
`(b, wt)` is a weight space of `(b', wt')` and `V'_{w'} = V_w`, the projections onto them agree
(both are the projection onto `V_w` along the sum of the other weight spaces). -/
theorem wtProj_eq_of_wtSpan_eq (h : ∀ u, ∃ u', wtSpan b wt u = wtSpan b' wt' u') {w w' : ℤ}
    (hw : wtSpan b' wt' w' = wtSpan b wt w) : wtProj b' wt' w' = wtProj b wt w := by
  refine b.ext fun j => ?_
  obtain ⟨u', hu'⟩ := h (wt j)
  have hj' : b j ∈ wtSpan b' wt' u' := hu' ▸ basis_mem_wtSpan j
  rw [wtProj_apply_of_mem_wtSpan hj', wtProj_basis]
  by_cases hj : wt j = w
  · have hmem : b j ∈ wtSpan b' wt' w' := by rw [hw, ← hj]; exact basis_mem_wtSpan j
    have : u' = w' := by
      by_contra hne
      exact b.ne_zero j (Submodule.disjoint_def.1 (disjoint_wtSpan hne) _ hj' hmem)
    rw [ite_eq_left this, ite_eq_left hj]
  · have : u' ≠ w' := by
      rintro rfl
      have hmem : b j ∈ wtSpan b wt w := hw ▸ hj'
      exact b.ne_zero j (Submodule.disjoint_def.1 (disjoint_wtSpan hj) _
        (basis_mem_wtSpan j) hmem)
    rw [ite_eq_right this, ite_eq_right hj]

theorem wtBlock_eq_of_wtSpan_eq (h : ∀ u, ∃ u', wtSpan b wt u = wtSpan b' wt' u') {w w' : ℤ}
    (hw : wtSpan b' wt' w' = wtSpan b wt w) (A : V →ₗ[K] V) :
    wtBlock b' wt' w' A = wtBlock b wt w A := by
  simp only [wtBlock, wtProj_eq_of_wtSpan_eq h hw]

/-- `wtBlock` on a weight that does not occur is the identity. -/
theorem wtBlock_eq_id_of_forall_ne {w : ℤ} (h : ∀ j, wt j ≠ w) (A : V →ₗ[K] V) :
    wtBlock b wt w A = LinearMap.id := by
  simp [wtBlock, wtProj_eq_zero_of_forall_ne h]

/-- Every vector is the sum of its weight projections. -/
theorem sum_wtProj_eq_self [Fintype ι] (x : V) :
    ∑ w ∈ Finset.univ.image wt, wtProj b wt w x = x := by
  apply b.repr.injective
  ext i
  rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single (wt i)]
  · rw [repr_wtProj, ite_eq_left rfl]
  · intro u _ hu; rw [repr_wtProj, ite_eq_right hu.symm]
  · intro hi; exact (hi (Finset.mem_image_of_mem wt (Finset.mem_univ i))).elim

open Polynomial in
/-- If `A` acts on `b i` by `c (wt i)` with `c` injective, then any `A`-invariant submodule `Z`
is closed under every weight projection `wtProj b wt w`. -/
theorem wtProj_mem_of_mapsTo [Finite ι] {A : V →ₗ[K] V} {c : ℤ → K} (hc : Function.Injective c)
    (hA : ∀ i, A (b i) = c (wt i) • b i) {Z : Submodule K V} (hZ : ∀ z ∈ Z, A z ∈ Z) {z : V}
    (hz : z ∈ Z) (w : ℤ) : wtProj b wt w z ∈ Z := by
  classical
  have := Fintype.ofFinite ι
  let q : K[X] := ∏ u ∈ (Finset.univ.image wt).erase w, C (c w - c u)⁻¹ * (X - C (c u))
  have hq : aeval A q z = wtProj b wt w z := by
    apply b.repr.injective
    ext i
    rw [b.repr_aeval_apply_of_apply_basis hA q z i, repr_wtProj]
    by_cases hw : wt i = w
    · rw [ite_eq_left hw]
      have heval : q.eval (c (wt i)) = 1 := by
        rw [hw, eval_prod]
        refine Finset.prod_eq_one fun u hu => ?_
        have hne : c w - c u ≠ 0 := sub_ne_zero.2 fun h => (Finset.mem_erase.1 hu).1 (hc h).symm
        simp [inv_mul_cancel₀ hne]
      rw [heval, one_mul]
    · rw [ite_eq_right hw]
      have hmem : wt i ∈ (Finset.univ.image wt).erase w :=
        Finset.mem_erase.2 ⟨hw, Finset.mem_image_of_mem wt (Finset.mem_univ i)⟩
      have heval : q.eval (c (wt i)) = 0 := by
        rw [eval_prod]
        exact Finset.prod_eq_zero hmem (by simp)
      rw [heval, zero_mul]
  rw [← hq]
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, LinearMap.add_apply]
    exact Z.add_mem hp₁ hp₂
  | monomial n a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply]
    refine Z.smul_mem a ?_
    clear a
    induction n with
    | zero => simpa using hz
    | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hZ _ ih

end WtSpan

section WtSpanQ

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
variable {ι ι' : Type*} {b : Basis ι K V} {wt : ι → ℤ} {b' : Basis ι' K V} {wt' : ι' → ℤ}

/-- The Levi subgroup preserves every weight space. -/
theorem mapsTo_wtSpan_of_mem_flagLevi {m : GSpin Q} (hm : m ∈ flagLevi (Q := Q) b wt) (w : ℤ) :
    ∀ v ∈ wtSpan b wt w, (specP Q m : Module.End K V) v ∈ wtSpan b wt w := by
  intro v hv
  have h := LinearMap.congr_fun (hm w) v
  simp only [LinearMap.comp_apply, wtProj_apply_of_mem_wtSpan hv, ↓reduceIte] at h
  exact h ▸ wtProj_mem_wtSpan b wt w _

/-- **The Levi subgroup depends only on the weight spaces** (up to relabelling). -/
theorem flagLevi_eq_of_wtSpan_eq (h : ∀ u, ∃ u', wtSpan b wt u = wtSpan b' wt' u')
    (h' : ∀ u', ∃ u, wtSpan b' wt' u' = wtSpan b wt u) :
    flagLevi (Q := Q) b' wt' = flagLevi (Q := Q) b wt := by
  ext g
  constructor
  · intro hg w
    obtain ⟨w', hw'⟩ := h w
    rw [← wtProj_eq_of_wtSpan_eq h hw'.symm]
    exact hg w'
  · intro hg w'
    obtain ⟨w, hw⟩ := h' w'
    rw [wtProj_eq_of_wtSpan_eq h hw]
    exact hg w

theorem mem_wtScalar_iff_wtSpan {g : GSpin Q} :
    g ∈ wtScalar Q b wt ↔
      ∃ t : ℤ → K, t 0 = 1 ∧ ∀ w, ∀ x ∈ wtSpan b wt w, specP Q g x = t w • x := by
  constructor
  · rintro ⟨t, ht0, ht⟩
    refine ⟨t, ht0, fun w x hx => ?_⟩
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      simp only [Set.mem_ofPred_eq] at hj
      rw [ht j, hj]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
    | smul a x _ hx => rw [map_smul, hx, smul_comm]
  · rintro ⟨t, ht0, ht⟩
    exact ⟨t, ht0, fun j => ht _ _ (basis_mem_wtSpan j)⟩

/-- **The split centre depends only on the weight spaces** (up to relabelling the nonzero
weights). -/
theorem wtScalar_le_of_wtSpan_eq (h' : ∀ u', ∃ u, wtSpan b' wt' u' = wtSpan b wt u)
    (h0 : wtSpan b' wt' 0 = wtSpan b wt 0) : wtScalar Q b wt ≤ wtScalar Q b' wt' := by
  classical
  intro g hg
  obtain ⟨t, ht0, ht⟩ := mem_wtScalar_iff_wtSpan.1 hg
  refine mem_wtScalar_iff_wtSpan.2 ⟨fun u' => if u' = 0 then 1 else t (h' u').choose,
    by simp, fun u' x hx => ?_⟩
  by_cases hu : u' = 0
  · subst hu
    simp only [↓reduceIte, one_smul]
    rw [ht 0 x (h0 ▸ hx), ht0, one_smul]
  · simp only [hu, ↓reduceIte]
    exact ht _ x ((h' u').choose_spec ▸ hx)

variable [Finite ι] [Finite ι']

theorem bform_eq_zero_of_mem_wtSpan (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0)
    {x y : V} {u v : ℤ} (hx : x ∈ wtSpan b wt u) (hy : y ∈ wtSpan b wt v) (h : u + v ≠ 0) :
    bform Q x y = 0 :=
  have := Fintype.ofFinite ι
  bform_eq_zero_of_isHomog_of_orth horth (isHomog_of_mem_wtSpan hx) (isHomog_of_mem_wtSpan hy) h

/-- A nonzero weight-`0` space is not a weight space of nonzero weight of another splitting: those
are totally isotropic, and `b` is nondegenerate on the weight-`0` space. -/
theorem eq_zero_of_wtSpan_zero_eq (hQ : IsNondeg Q)
    (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0)
    (horth' : ∀ i j, wt' i + wt' j ≠ 0 → bform Q (b' i) (b' j) = 0) {u' : ℤ}
    (hu : wtSpan b wt 0 = wtSpan b' wt' u') (hne : wtSpan b wt 0 ≠ ⊥) : u' = 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨j, hj⟩ := exists_wt_eq_of_wtSpan_ne_bot hne
  obtain ⟨k, hk, hjk⟩ := exists_bform_ne_of_orth hQ horth j
  by_contra hu0
  refine hjk (bform_eq_zero_of_mem_wtSpan horth' (u := u') (v := u') ?_ ?_ (by omega))
  · rw [← hu, ← hj]; exact basis_mem_wtSpan j
  · rw [← hu, show (0 : ℤ) = wt k by omega]; exact basis_mem_wtSpan k

/-- **The weight-`0` spaces agree** when the families of weight spaces have the same members. -/
theorem wtSpan_zero_eq_of_wtSpan_eq (hQ : IsNondeg Q)
    (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0)
    (horth' : ∀ i j, wt' i + wt' j ≠ 0 → bform Q (b' i) (b' j) = 0)
    (h : ∀ u, ∃ u', wtSpan b wt u = wtSpan b' wt' u')
    (h' : ∀ u', ∃ u, wtSpan b' wt' u' = wtSpan b wt u) :
    wtSpan b' wt' 0 = wtSpan b wt 0 := by
  obtain ⟨u', hu'⟩ := h 0
  by_cases hne : wtSpan b wt 0 = ⊥
  · obtain ⟨u, hu⟩ := h' 0
    by_cases hne' : wtSpan b' wt' 0 = ⊥
    · rw [hne, hne']
    · have := eq_zero_of_wtSpan_zero_eq hQ horth' horth hu hne'
      rw [hu, this]
  · have := eq_zero_of_wtSpan_zero_eq hQ horth horth' hu' hne
    rw [hu', this]


/-- The weight-zero space of a splitting basis with `b(bᵢ, bⱼ) = 0` unless `wtᵢ + wtⱼ = 0` is
nondegenerate (it is orthogonal to the basis vectors of nonzero weight). -/
theorem isNondeg_comp_wtSpan_zero (hQ : IsNondeg Q)
    (horth : ∀ i j, wt i + wt j ≠ 0 → bform Q (b i) (b j) = 0) :
    IsNondeg (Q.comp (wtSpan b wt 0).subtype) := by
  have := Fintype.ofFinite ι
  refine (isNondeg_iff _).2 fun m hm => Subtype.ext ((isNondeg_iff Q).1 hQ m fun v => ?_)
  rw [← b.sum_repr v, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul]
  by_cases hi : wt i = 0
  · have hbi : b i ∈ wtSpan b wt 0 := hi ▸ basis_mem_wtSpan i
    rw [show bform Q m (b i) = 0 by
      rw [← bform_comp_subtype Q _ m ⟨b i, hbi⟩]; exact hm ⟨b i, hbi⟩, smul_zero]
  · rw [bform_eq_zero_of_mem_wtSpan horth m.2 (basis_mem_wtSpan i) (by omega), smul_zero]

end WtSpanQ

/-! ### Reindexing and rescaling a basis -/

section Rebase

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
variable {ι : Type*} {b : Basis ι K V} {wt : ι → ℤ}
variable [Fintype ι] {κ : Type*} [Fintype κ]

omit [Invertible (2 : K)] [Fintype ι] [Fintype κ] in
/-- Reindexing and rescaling the basis does not change the weight spaces. -/
theorem wtSpan_reindexUnits (e : ι ≃ κ) (u : κ → Kˣ) (w : ℤ) :
    wtSpan ((b.reindex e).unitsSMul u) (wt ∘ e.symm) w = wtSpan b wt w := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, hi, rfl⟩
    rw [Basis.unitsSMul_apply, Basis.reindex_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e.symm i, hi, rfl⟩)
  · rintro _ ⟨j, hj, rfl⟩
    have : b j = (u (e j))⁻¹ • (b.reindex e).unitsSMul u (e j) := by
      rw [Basis.unitsSMul_apply, Basis.reindex_apply, Equiv.symm_apply_apply, smul_smul,
        inv_mul_cancel, one_smul]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨e j, ?_, rfl⟩)
    simpa using hj

end Rebase

/-! ## 2. Determinant duality -/

section DetDuality

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} {F : IsotropicFlag Q}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι K V} {wt : ι → ℤ}

theorem toMatrix_specP_eq_zero_of_wt_ne {g : GSpin Q} (hg : g ∈ flagLevi (Q := Q) b wt) {i j : ι}
    (h : wt i ≠ wt j) : LinearMap.toMatrix b b (specP Q g : V →ₗ[K] V) i j = 0 := by
  rw [LinearMap.toMatrix_apply]
  exact mem_flagLevi_iff.1 hg j i h

omit [Invertible (2 : K)] in
/-- **Determinant of a weight-preserving map**: the product of the determinants of its diagonal
blocks (`Matrix.BlockTriangular.det`). -/
theorem det_eq_prod_toSquareBlock {A : V →ₗ[K] V} (hA : ∀ j, A (b j) ∈ wtSpan b wt (wt j)) :
    LinearMap.det A = ∏ a ∈ Finset.univ.image wt,
      ((LinearMap.toMatrix b b A).toSquareBlock wt a).det := by
  rw [← LinearMap.det_toMatrix b]
  refine Matrix.BlockTriangular.det fun i j hij => ?_
  rw [LinearMap.toMatrix_apply]
  exact isHomog_of_mem_wtSpan (hA j) i (ne_of_gt hij)

theorem det_wtBlock_eq_det_toSquareBlockProp {g : GSpin Q} (hg : g ∈ flagLevi (Q := Q) b wt)
    (w : ℤ) : LinearMap.det (wtBlock b wt w (specP Q g : V →ₗ[K] V)) =
      ((LinearMap.toMatrix b b (specP Q g : V →ₗ[K] V)).toSquareBlockProp
        (fun i => wt i = w)).det := by
  set A := LinearMap.toMatrix b b (specP Q g : V →ₗ[K] V) with hAdef
  set N := LinearMap.toMatrix b b (wtBlock b wt w (specP Q g : V →ₗ[K] V))
  have hN : ∀ i j, N i j = if wt j = w then A i j else if i = j then 1 else 0 := by
    intro i j
    simp only [N, hAdef]
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp only [wtBlock, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub,
      Finsupp.add_apply, Finsupp.sub_apply, repr_wtProj, b.repr_self, Finsupp.single_apply,
      LinearEquiv.coe_coe]
    have h0 := fun (h : wt i ≠ wt j) => mem_flagLevi_iff.1 hg j i h
    by_cases hij : j = i
    · subst hij; by_cases hj : wt j = w <;> simp [hj]
    · have hij' : ¬ i = j := Ne.symm hij
      by_cases hj : wt j = w <;> by_cases hi : wt i = w
      · simp [hj, hi, hij']
      · simp [hj, hi, hij', h0 (by rw [hj]; exact hi)]
      · simp [hj, hi, hij', h0 (by rw [hi]; exact Ne.symm hj)]
      · simp [hj, hi, hij']
  rw [← LinearMap.det_toMatrix b, twoBlockTriangular_det N (fun i => wt i = w) ?_]
  · have h1 : N.toSquareBlockProp (fun i => ¬ wt i = w) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      rw [toSquareBlockProp_def, of_apply, hN]
      simp only [hj, ite_false]
      by_cases h : i = j
      · subst h; simp
      · rw [ite_eq_right h, one_apply_ne (by simpa [Subtype.ext_iff] using h)]
    have h2 : N.toSquareBlockProp (fun i => wt i = w) =
        A.toSquareBlockProp (fun i => wt i = w) := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      rw [toSquareBlockProp_def, toSquareBlockProp_def, of_apply, of_apply, hN]
      simp [hj]
    change (N.toSquareBlockProp (fun i => wt i = w)).det *
        (N.toSquareBlockProp (fun i => ¬ wt i = w)).det = _
    rw [h1, h2, det_one, mul_one]
  · intro i hi j hj
    rw [hN, ite_eq_left hj]
    exact toMatrix_specP_eq_zero_of_wt_ne hg (by rwa [hj])

omit [DecidableEq ι] in
/-- A sum over `ι` of a function vanishing off `{wt = w}` is a sum over `{wt = w}`. -/
theorem sum_eq_sum_subtype_of_wt {M : Type*} [AddCommMonoid M] (wt : ι → ℤ) (w : ℤ) (f : ι → M)
    (hf : ∀ i, wt i ≠ w → f i = 0) :
    ∑ i, f i = ∑ i : {i // wt i = w}, f i := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => wt i = w) f
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun i : {i // ¬ wt i = w} => f i)
    (fun i _ => hf i.1 i.2), add_zero] at h
  exact h.symm

/-- **The pairing of `V_w` with `V_{−w}`**: for `g` in the Levi subgroup, with `a`, `c` the blocks
of `P(g)` on `V_w`, `V_{−w}` and `B` the Gram matrix `b(b_s, b_t)` (`wt s = w`, `wt t = −w`),
`aᵀ B c = B` (`P(g)` preserves `b`). -/
theorem transpose_mul_gram_mul {g : GSpin Q} (hg : g ∈ flagLevi (Q := Q) b wt) (w : ℤ) :
    ((LinearMap.toMatrix b b (specP Q g : V →ₗ[K] V)).toSquareBlockProp (fun i => wt i = w))ᵀ *
        (of fun (s : {i // wt i = w}) (t : {i // wt i = -w}) => bform Q (b s) (b t)) *
        (LinearMap.toMatrix b b (specP Q g : V →ₗ[K] V)).toSquareBlockProp
          (fun i => wt i = -w) =
      of fun (s : {i // wt i = w}) (t : {i // wt i = -w}) => bform Q (b s) (b t) := by
  set A := LinearMap.toMatrix b b (specP Q g : V →ₗ[K] V) with hAdef
  have hA : ∀ j, specP Q g (b j) = ∑ i, A i j • b i := fun j => by
    rw [hAdef]; simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_coe]; exact (b.sum_repr _).symm
  have h0 : ∀ i j, wt i ≠ wt j → A i j = 0 := fun i j h => toMatrix_specP_eq_zero_of_wt_ne hg h
  ext s t
  have e := bform_specP g (b s) (b t)
  rw [hA, hA] at e
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at e
  rw [of_apply, ← e, sum_eq_sum_subtype_of_wt wt (-w)
    (fun x => A x t * ∑ x1, A x1 s * bform Q (b x1) (b x))
    (fun x hx => by rw [h0 x t (by rw [t.2]; exact hx), zero_mul])]
  simp only [Matrix.mul_apply, transpose_apply, toSquareBlockProp_def, of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_eq_sum_subtype_of_wt wt w (fun x1 => A x1 s * bform Q (b x1) (b j))
    (fun x1 hx => by rw [h0 x1 s (by rw [s.2]; exact hx), zero_mul]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Determinant duality on the Levi subgroup**: `det(P(g)|_{V_{−w}}) · det(P(g)|_{V_w}) = 1` for
`g ∈ M_F` (`V_w`, `V_{−w}` are paired perfectly by `b`, and `P(g)` preserves `b`:
`transpose_mul_gram_mul`). -/
theorem det_toSquareBlockProp_neg_mul (hQ : IsNondeg Q) (hs : IsFlagSplitting F b wt)
    {g : GSpin Q} (hg : g ∈ flagLevi (Q := Q) b wt) (w : ℤ) :
    ((LinearMap.toMatrix b b (specP Q g : V →ₗ[K] V)).toSquareBlockProp
        (fun i => wt i = -w)).det *
      ((LinearMap.toMatrix b b (specP Q g : V →ₗ[K] V)).toSquareBlockProp
        (fun i => wt i = w)).det = 1 := by
  set A := LinearMap.toMatrix b b (specP Q g : V →ₗ[K] V)
  set a := A.toSquareBlockProp (fun i => wt i = w)
  set c := A.toSquareBlockProp (fun i => wt i = -w)
  set B : Matrix {i // wt i = w} {i // wt i = -w} K := of fun s t => bform Q (b s) (b t)
  have key : aᵀ * B * c = B := transpose_mul_gram_mul hg w
  let e : {i // wt i = -w} ≃ {i // wt i = w} := Fintype.equivOfCardEq (hs.card_wt_neg hQ w)
  set B' := B.submatrix id e.symm
  set c' := c.submatrix e.symm e.symm
  have h1 : B' * c' = (B * c).submatrix id e.symm := submatrix_mul_equiv B c id e.symm e.symm
  have h2 : aᵀ * (B * c).submatrix id e.symm = (aᵀ * (B * c)).submatrix id e.symm := rfl
  have key' : aᵀ * B' * c' = B' := by
    rw [Matrix.mul_assoc, h1, h2, ← Matrix.mul_assoc, key]
  have hB' : B'.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
    set y : V := ∑ s, v s • b (e.symm s)
    have hy : ∀ k, wt k = -(-w) → bform Q (b k) y = 0 := by
      intro k hk
      rw [neg_neg] at hk
      have := congrFun hv ⟨k, hk⟩
      simp only [mulVec, dotProduct, B', B, submatrix_apply, of_apply, id, Pi.zero_apply] at this
      simp only [y, map_sum, map_smul, smul_eq_mul]
      rw [← this]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    apply hv0
    funext s
    have h := hs.repr_eq_zero_of_bform hQ hy (e.symm s).2
    have hinj : ∀ s', (e.symm s' : ι) = e.symm s → s' = s :=
      fun s' h => e.symm.injective (Subtype.ext h)
    simp only [y, map_sum, map_smul, b.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at h
    rw [Finset.sum_eq_single s
      (fun s' _ hs' => by rw [ite_eq_right (fun h => hs' (hinj s' h.symm)), mul_zero])
      (by simp), ite_eq_left rfl, mul_one] at h
    exact h
  have hdet := congrArg det key'
  rw [det_mul, det_mul, det_transpose] at hdet
  have hc : c'.det = c.det := det_submatrix_equiv_self e.symm c
  rw [hc] at hdet
  have h3 : a.det * c.det * B'.det = 1 * B'.det :=
    calc a.det * c.det * B'.det = a.det * B'.det * c.det := by ring
      _ = 1 * B'.det := by rw [hdet, one_mul]
  rw [mul_comm]; exact mul_right_cancel₀ hB' h3

/-- **Determinant duality**: `det(P(g)|_{V_{−w}}) · det(P(g)|_{V_w}) = 1` for `g ∈ M_F`, written
with the weights `−wt` of the opposite datum.  On the split centre `wtScalar` this is the scalar
statement `t(w) t(−w) = 1` of `mul_neg_eq_one_of_orth` raised to `dim V_w = dim V_{−w}`. -/
theorem det_wtBlock_neg_mul (hQ : IsNondeg Q) (hs : IsFlagSplitting F b wt) {g : GSpin Q}
    (hg : g ∈ flagLevi (Q := Q) b wt) (w : ℤ) :
    LinearMap.det (wtBlock b (-wt) w (specP Q g : V →ₗ[K] V)) *
      LinearMap.det (wtBlock b wt w (specP Q g : V →ₗ[K] V)) = 1 := by
  rw [wtBlock_neg_wt, det_wtBlock_eq_det_toSquareBlockProp hg,
    det_wtBlock_eq_det_toSquareBlockProp hg, det_toSquareBlockProp_neg_mul hQ hs hg w]

end DetDuality

/-! ## 3. Weights of a splitting -/

section Weights

/-- The weight filtration space `flagWt Fl u` is spanned by the basis vectors of weight `≥ u`. -/
theorem IsFlagSplitting.flagWt_eq_span {K V : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (hs : IsFlagSplitting Fl b wt) (u : ℤ) :
    flagWt Fl u = Submodule.span K (b '' {i | u ≤ wt i}) := by
  ext v
  rw [hs.mem_flagWt_iff]
  constructor
  · intro hv
    rw [← b.sum_repr v]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : wt i < u
    · rw [hv i hi, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, show u ≤ wt i by omega, rfl⟩)
  · intro hv
    refine Submodule.span_induction (p := fun v _ => ∀ i, wt i < u → b.repr v i = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, hj, rfl⟩ i hi
      have hji : j ≠ i := fun h => by subst h; simp only [Set.mem_ofPred_eq] at hj; omega
      simp [b.repr_self, hji]
    · intro i _; simp
    · intro x y _ _ hx hy i hi; simp [hx i hi, hy i hi]
    · intro c x _ hx i hi; simp [hx i hi]

/-- The dimension of `flagWt Fl u` equals the number of basis vectors of weight `≥ u`. -/
theorem IsFlagSplitting.finrank_flagWt_eq_card {K V : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (hs : IsFlagSplitting Fl b wt) (u : ℤ) :
    Module.finrank K (flagWt Fl u) = Fintype.card {i // u ≤ wt i} := by
  have heq : flagWt Fl u =
      Submodule.span K (Set.range (b ∘ (Subtype.val : {i // u ≤ wt i} → ι))) := by
    rw [hs.flagWt_eq_span]; congr 1; ext v; simp
  rw [heq, finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)]

/-- The opposite of a full flag is full. -/
theorem IsFlagSplitting.isFull_oppFlag {K V : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt) (h : Fl.IsFull) : (hs.oppFlag hQ).IsFull := by
  classical
  refine ⟨h.1, fun i => ?_⟩
  have hs' := hs.isFlagSplitting_oppFlag hQ
  let e : ι ≃ ι := Equiv.ofFiberEquiv (f := -wt) (g := wt) fun c =>
    (Equiv.subtypeEquivRight fun j => by simp [neg_eq_iff_eq_neg]).trans
      (Fintype.equivOfCardEq (hs.card_wt_neg hQ c))
  have he : ∀ j, wt (e j) = -wt j := fun j => Equiv.ofFiberEquiv_map _ j
  rw [IsotropicFlag.sub_eq_flagWt, hs'.finrank_flagWt_eq_card]
  refine Eq.trans ?_ (h.2 i)
  refine Eq.trans ?_ (congrArg (fun U : Submodule K V => finrank K U)
    (Fl.sub_eq_flagWt (i : Fin (Fl.len + 1)))).symm
  rw [hs.finrank_flagWt_eq_card]
  refine Fintype.card_congr (e.subtypeEquiv fun j => ?_)
  rw [he]
  rfl

/-- The number of positive-weight basis vectors equals the number of negative-weight ones. -/
theorem IsFlagSplitting.card_wt_pos_eq_neg {K V : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} {Fl : IsotropicFlag Q}
    {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ} (hQ : IsNondeg Q)
    (hs : IsFlagSplitting Fl b wt) :
    Fintype.card {i // 1 ≤ wt i} = Fintype.card {i // wt i ≤ -1} := by
  classical
  have hp : Fintype.card {i // 1 ≤ wt i} =
      ∑ w ∈ Finset.Icc (1 : ℤ) Fl.len, Fintype.card {i // wt i = w} := by
    simp_rw [Fintype.card_subtype]
    rw [← Finset.card_biUnion]
    · congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      exact ⟨fun h => ⟨wt i, ⟨h, hs.wt_le i⟩, rfl⟩, fun ⟨_, hw, heq⟩ => heq ▸ hw.1⟩
    · intro a _ b _ hab
      exact Finset.disjoint_filter.2 fun i _ ha hb => hab (ha.symm.trans hb)
  have hn : Fintype.card {i // wt i ≤ -1} =
      ∑ w ∈ Finset.Icc (1 : ℤ) Fl.len, Fintype.card {i // wt i = -w} := by
    simp_rw [Fintype.card_subtype]
    rw [← Finset.card_biUnion]
    · congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      exact ⟨fun h => ⟨-wt i, ⟨by omega, by have := hs.neg_len_le i; omega⟩, by omega⟩,
        fun ⟨_, hw, heq⟩ => by omega⟩
    · intro a _ b _ hab
      exact Finset.disjoint_filter.2 fun i _ ha hb => hab (by omega)
  rw [hp, hn]
  exact Finset.sum_congr rfl fun w _ => (hs.card_wt_neg hQ w).symm

/-- A weight `w` of a flag splitting either does not occur, or is `±(i + 1)` for some
`i < len`, or is `0`. -/
theorem IsFlagSplitting.wt_trichotomy {K V : Type*} [Field K]
    [Invertible (2 : K)] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}
    (hs : IsFlagSplitting Fl b wt) (w : ℤ) :
    (∀ j, wt j ≠ w) ∨ w = 0 ∨ ∃ i : Fin Fl.len, ((i : ℤ) + 1 = w ∨ (i : ℤ) + 1 = -w) := by
  by_cases h : ∃ j, wt j = w
  · obtain ⟨j, rfl⟩ := h
    right
    have h1 := hs.wt_le j
    have h2 := hs.neg_len_le j
    rcases lt_trichotomy (wt j) 0 with hlt | heq | hgt
    · exact Or.inr ⟨⟨(-wt j - 1).toNat, by omega⟩, Or.inr (by simp; omega)⟩
    · exact Or.inl heq
    · exact Or.inr ⟨⟨(wt j - 1).toNat, by omega⟩, Or.inl (by simp; omega)⟩
  · push Not at h
    exact Or.inl h

/-- **`log ‖det(m|_{V_w})‖` on the Levi subgroup** is `0` when `w` does not occur, and
`± log ‖det(m|_{V_{i+1}})‖` for some `i < len` otherwise, provided `w ≠ 0` or the weight `0` does
not occur (determinant duality `det_wtBlock_neg_mul` for `w < 0`). -/
theorem IsFlagSplitting.log_det_wtBlock_cases {K V : Type*}
    [NontriviallyNormedField K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {Fl : IsotropicFlag Q} {ι : Type*} [Fintype ι] {b : Basis ι K V}
    {wt : ι → ℤ} (hQ : IsNondeg Q) (hs : IsFlagSplitting Fl b wt) (w : ℤ)
    (hw : w = 0 → ∀ j, wt j ≠ 0) :
    (∀ g ∈ flagLevi (Q := Q) b wt,
      Real.log ‖LinearMap.det (wtBlock b wt w (specP Q g : V →ₗ[K] V))‖ = 0) ∨
    ∃ (s : ℝ) (i : Fin Fl.len), ∀ g ∈ flagLevi (Q := Q) b wt,
      Real.log ‖LinearMap.det (wtBlock b wt w (specP Q g : V →ₗ[K] V))‖ =
        s * Real.log ‖LinearMap.det (wtBlock b wt ((i : ℤ) + 1) (specP Q g : V →ₗ[K] V))‖ := by
  classical
  rcases hs.wt_trichotomy w with h | h | ⟨i, hi | hi⟩
  · exact Or.inl fun g _ => by
      rw [wtBlock_eq_id_of_forall_ne h, LinearMap.det_id, norm_one, Real.log_one]
  · exact Or.inl fun g _ => by
      rw [wtBlock_eq_id_of_forall_ne (by subst h; exact hw rfl), LinearMap.det_id, norm_one,
        Real.log_one]
  · exact Or.inr ⟨1, i, fun g _ => by rw [one_mul, hi]⟩
  · refine Or.inr ⟨-1, i, fun g hg => ?_⟩
    have h := det_wtBlock_neg_mul hQ hs hg ((i : ℤ) + 1)
    rw [wtBlock_neg_wt, hi, neg_neg] at h
    rw [eq_inv_of_mul_eq_one_left h, norm_inv, Real.log_inv, neg_one_mul, hi]

end Weights

/-- `∑ᵢ f(wtᵢ) = 0` for an odd `f` when the weights `w` and `−w` have the same multiplicity. -/
theorem sum_odd_wt_eq_zero {ι : Type*} [Fintype ι] {wt : ι → ℤ}
    (hcard : ∀ w, Fintype.card {i // wt i = -w} = Fintype.card {i // wt i = w}) (f : ℤ → ℤ)
    (hf : ∀ w, f (-w) = -f w) : ∑ i, f (wt i) = 0 := by
  classical
  have hcard' : ∀ w, (Finset.univ.filter fun i => wt i = -w).card =
      (Finset.univ.filter fun i => wt i = w).card := fun w => by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, hcard]
  have hf0 : f 0 = 0 := by have := hf 0; rw [neg_zero] at this; omega
  rw [Finset.sum_comp]
  refine Finset.sum_involution (fun w _ => -w) (fun w _ => ?_) (fun w _ hne => ?_)
    (fun w hw => ?_) (fun w _ => neg_neg w)
  · rw [hcard', hf, smul_neg, add_neg_cancel]
  · intro h
    have : w = 0 := by omega
    subst this
    exact hne (by rw [hf0, smul_zero])
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hw
    have hpos : 0 < (Finset.univ.filter fun i => wt i = -w).card := by
      rw [hcard']
      exact Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨k, hk⟩ := Finset.card_pos.1 hpos
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩

section DetZero

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {Q : QuadraticForm K V} {F : IsotropicFlag Q}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Module.Basis ι K V} {wt : ι → ℤ}

/-- **The weight-zero block of a Levi element has determinant one**: `det P(g) = 1` is the product of
the determinants of the weight blocks, and the blocks of weights `w`, `−w` have inverse
determinants (`det_wtBlock_neg_mul`). -/
theorem det_wtBlock_zero_eq_one (hQ : IsNondeg Q) (hs : IsFlagSplitting F b wt) {g : GSpin Q}
    (hg : g ∈ flagLevi (Q := Q) b wt) :
    LinearMap.det (wtBlock b wt 0 (specP Q g : V →ₗ[K] V)) = 1 := by
  classical
  by_cases h0 : 0 ∈ Finset.univ.image wt
  swap
  · rw [wtBlock_eq_id_of_forall_ne (fun j hj => h0 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)),
      LinearMap.det_id]
  have hsw : ∀ j, (specP Q g : V →ₗ[K] V) (b j) ∈ wtSpan b wt (wt j) := fun j =>
    isHomog_iff_mem_wtSpan.1 (mem_flagLevi_iff.1 hg j)
  have himg : ∀ a ∈ Finset.univ.image wt, -a ∈ Finset.univ.image wt := by
    intro a ha
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 ha
    have hc := hs.card_wt_neg hQ a
    have : 0 < Fintype.card {i // wt i = -a} := by
      rw [hc]; exact Fintype.card_pos_iff.2 ⟨⟨j, hj⟩⟩
    obtain ⟨⟨k, hk⟩⟩ := Fintype.card_pos_iff.1 this
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩
  have h := det_specP g
  rw [det_eq_prod_toSquareBlock hsw] at h
  rw [Finset.prod_eq_of_mul_neg himg h0 _ fun a _ _ => ?_] at h
  · rw [det_wtBlock_eq_det_toSquareBlockProp hg]
    exact h
  · have := det_toSquareBlockProp_neg_mul hQ hs hg a
    rw [mul_comm]; exact this

end DetZero

end GSpinGGP
