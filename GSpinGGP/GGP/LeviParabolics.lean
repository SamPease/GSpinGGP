/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.FlagRefinement
import GSpinGGP.Foundations.HypPairEigen
import GSpinGGP.Foundations.OrthogonalSum

/-!
# Parabolic subgroups with a given reduced flag Levi subgroup

Let `(V, Q)` be a finite-dimensional nondegenerate quadratic space over a field `K` of
characteristic different from `2` having an element `τ ∈ Kˣ` of infinite multiplicative order,
and let `(F₀, b, wt)` be a reduced flag splitting (`wtSpan b wt 0` is not a hyperbolic plane),
with Levi subgroup `M₀ = flagLevi b wt`.

This file classifies the isotropic flags `F'` whose stabilizer `flagStab F'` has `M₀` as a Levi
subgroup (`M₀ ≤ flagStab F'` and `flagStab F' = M₀ · flagUnip F'`):

* Every `M₀`-invariant subspace is a sum of its intersections with the weight spaces `V_w`
  (`wtProj_mem_of_flagLevi_inv`, via the cocharacter lift `exists_cochar_lift_of_orth` and
  `wtProj_mem_of_mapsTo`).
* For `w ≠ 0`, `M₀` acts irreducibly on `V_w` (`wtSpan_le_of_flagLevi_inv`, via
  `gspinTransvection`).
* Because `V_0` is not a hyperbolic plane, no `M₀`-invariant totally isotropic subspace meets `V_0`
  nontrivially (`inf_wtSpan_zero_eq_bot_of_isTotallyIsotropic`).
* Consequently each step `F'.sub (i + 1) / F'.sub i` adds a single nonzero weight space `V_w`,
  and outside `F'.top ⊕ (F'.top)^*` at most a single pair `{w, -w}` can remain.
* Refining by that pair when present produces a weight grading `wt'` of length `F₀.len` with the
  same weight spaces as `wt` (and the same weight-`0` space) whose flag `F''` has
  `flagStab F'' = flagStab F'` and `flagUnip F'' = flagUnip F'`
  (`exists_isWtGrading_flagStab_eq_of_isLevi`).

Two consequences of the first three points:

* the weight spaces are determined by `M₀` up to relabelling, among reduced splittings
  (`range_wtSpan_eq_of_flagLevi_eq`);
* for any splitting, reduced or not, there are finitely many `M₀`-invariant totally isotropic
  subspaces (`finite_flagLevi_inv_isTotallyIsotropic`), hence finitely many flag stabilizers
  containing `M₀` (`finite_flagStab_ge_flagLevi`), and `𝒫(M)` is finite
  (`GGPData.FlagLeviDatum.finite_parabolics`).
-/

noncomputable section

open Module

namespace GSpinGGP

section LeviParabolics

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V}
variable {F₀ : IsotropicFlag Q} {ι : Type*} [Fintype ι] {b : Basis ι K V} {wt : ι → ℤ}

/-- Every nonzero vector in `V_w` pairs to `1` with some vector in `V_{-w}`. -/
private theorem exists_dual_eq_one (hQ : IsNondeg Q) (hs : IsFlagSplitting F₀ b wt) {w : ℤ}
    {x : V} (hx : x ∈ wtSpan b wt w) (hx0 : x ≠ 0) :
    ∃ e ∈ wtSpan b wt (-w), bform Q x e = 1 := by
  by_contra h
  push Not at h
  refine hx0 (b.repr.injective (Finsupp.ext fun i => ?_))
  rw [map_zero, zero_apply]
  by_cases hi : wt i = w
  · refine hs.repr_eq_zero_of_bform hQ (c := w) (fun k hk => ?_) hi
    by_contra hne
    have hne' : bform Q x (b k) ≠ 0 := fun h0 => hne (by rwa [bform_comm])
    have hbk : b k ∈ wtSpan b wt (-w) := hk ▸ basis_mem_wtSpan k
    have := h ((bform Q x (b k))⁻¹ • b k) (Submodule.smul_mem _ _ hbk)
    rw [map_smul, smul_eq_mul] at this
    exact this (inv_mul_cancel₀ hne')
  · exact isHomog_of_mem_wtSpan hx i hi

/-- On a weight space `V_w`, any nonzero `x` and `y ∉ K ∙ x` admit `e ∈ V_{-w}` with `b(x, e) = 1`
and `b(y, e) = 0`. -/
private theorem exists_dual_one_zero (hQ : IsNondeg Q) (hs : IsFlagSplitting F₀ b wt) {w : ℤ}
    {x y : V} (hx : x ∈ wtSpan b wt w) (hy : y ∈ wtSpan b wt w) (hx0 : x ≠ 0)
    (hyx : y ∉ Submodule.span K ({x} : Set V)) :
    ∃ e ∈ wtSpan b wt (-w), bform Q x e = 1 ∧ bform Q y e = 0 := by
  by_cases h : ∃ e ∈ wtSpan b wt (-w), bform Q y e = 0 ∧ bform Q x e ≠ 0
  · obtain ⟨e, hew, hye, hxe⟩ := h
    refine ⟨(bform Q x e)⁻¹ • e, Submodule.smul_mem _ _ hew, ?_, ?_⟩
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hxe]
    · rw [map_smul, smul_eq_mul, hye, mul_zero]
  · exfalso
    push Not at h
    have hy0 : y ≠ 0 := fun h0 => hyx (h0 ▸ Submodule.zero_mem _)
    obtain ⟨e₀, he₀w, hye₀⟩ := exists_dual_eq_one hQ hs hy hy0
    set c : K := bform Q x e₀
    have hcomb : x - c • y = 0 := by
      refine b.repr.injective (Finsupp.ext fun i => ?_)
      rw [map_zero, zero_apply]
      by_cases hi : wt i = w
      · refine hs.repr_eq_zero_of_bform hQ (c := w) (fun k hk => ?_) hi
        have hbk : b k ∈ wtSpan b wt (-w) := hk ▸ basis_mem_wtSpan k
        set e : V := b k - bform Q y (b k) • e₀
        have hew : e ∈ wtSpan b wt (-w) := Submodule.sub_mem _ hbk (Submodule.smul_mem _ _ he₀w)
        have hye : bform Q y e = 0 := by simp [e, map_sub, map_smul, hye₀]
        have hxe : bform Q x e = 0 := h e hew hye
        rw [bform_comm, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        simp only [e, map_sub, map_smul, smul_eq_mul] at hxe
        linear_combination hxe
      · exact isHomog_of_mem_wtSpan (Submodule.sub_mem _ hx (Submodule.smul_mem _ c hy)) i hi
    have hxc : x = c • y := sub_eq_zero.1 hcomb
    have hc0 : c ≠ 0 := fun h0 => hx0 (by rw [hxc, h0, zero_smul])
    refine hyx (Submodule.mem_span_singleton.2 ⟨c⁻¹, ?_⟩)
    rw [hxc, inv_smul_smul₀ hc0]

/-- A `flagLevi b wt`-invariant subspace is closed under every weight projection `wtProj b wt w`,
given an element `τ ∈ Kˣ` of infinite multiplicative order. -/
theorem wtProj_mem_of_flagLevi_inv (hQ : IsNondeg Q) (hs : IsFlagSplitting F₀ b wt)
    (hτ : ∃ τ : K, τ ≠ 0 ∧ Function.Injective (fun k : ℤ => τ ^ k))
    {Z : Submodule K V} (hZ : ∀ m ∈ flagLevi (Q := Q) b wt, ∀ z ∈ Z, specP Q m z ∈ Z)
    {z : V} (hz : z ∈ Z) (w : ℤ) : wtProj b wt w z ∈ Z := by
  classical
  have := Module.Finite.of_basis b
  obtain ⟨τ, hτ0, hτinj⟩ := hτ
  obtain ⟨T, hT⟩ := hs.exists_cochar_lift hQ hτ0
  have hTM : T ∈ flagLevi (Q := Q) b wt := by
    refine mem_flagLevi_iff.2 fun j i hij => ?_
    rw [hT, map_smul, b.repr_self, smul_apply,
      Finsupp.single_eq_of_ne (fun h : i = j => hij (h ▸ rfl)), smul_zero]
  exact wtProj_mem_of_mapsTo hτinj hT (hZ T hTM) hz w

/-- For `w ≠ 0`, `flagLevi b wt` acts irreducibly on `wtSpan b wt w`: any `flagLevi b wt`-invariant
subspace containing a nonzero vector of `wtSpan b wt w` contains all of `wtSpan b wt w`. -/
theorem wtSpan_le_of_flagLevi_inv (hQ : IsNondeg Q) (hs : IsFlagSplitting F₀ b wt) {w : ℤ}
    (hw : w ≠ 0) {Z : Submodule K V}
    (hZ : ∀ m ∈ flagLevi (Q := Q) b wt, ∀ z ∈ Z, specP Q m z ∈ Z)
    {x : V} (hxZ : x ∈ Z) (hxw : x ∈ wtSpan b wt w) (hx0 : x ≠ 0) :
    wtSpan b wt w ≤ Z := by
  intro y hyw
  by_cases hyx : y ∈ Submodule.span K ({x} : Set V)
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hyx
    exact Z.smul_mem c hxZ
  obtain ⟨e, hew, hxe, hye⟩ := exists_dual_one_zero hQ hs hxw hyw hx0 hyx
  have hQe : Q e = 0 := by
    rw [← QuadraticMap.associated_eq_self_apply K Q]
    exact bform_eq_zero_of_mem_wtSpan hs.orth hew hew (by omega)
  have hQy : Q y = 0 := by
    rw [← QuadraticMap.associated_eq_self_apply K Q]
    exact bform_eq_zero_of_mem_wtSpan hs.orth hyw hyw (by omega)
  have hey : bform Q e y = 0 := by rw [bform_comm]; exact hye
  set g : GSpin Q := gspinTransvection hQ hQe hey
  have hgM : g ∈ flagLevi (Q := Q) b wt :=
    gspinTransvection_mem_flagLevi hQ hs.orth hew (by rwa [neg_neg]) hQe hey
  have hgx : specP Q g x ∈ Z := hZ g hgM x hxZ
  rw [specP_gspinTransvection, hQy, mul_zero, zero_mul, zero_smul, sub_zero,
    bform_comm Q e x, hxe, mul_one, bform_eq_zero_of_mem_wtSpan hs.orth hyw hxw (by omega),
    mul_zero, zero_smul, sub_zero] at hgx
  have h2y : (2 : K) • y ∈ Z := by
    have := Z.sub_mem hgx hxZ
    rwa [add_sub_cancel_left] at this
  have := Z.smul_mem (⅟(2 : K)) h2y
  rwa [smul_smul, invOf_mul_self, one_smul] at this

/-- When `V_0` is not a hyperbolic plane, no `flagLevi b wt`-invariant totally isotropic subspace
meets `V_0` nontrivially. -/
theorem inf_wtSpan_zero_eq_bot_of_isTotallyIsotropic (hQ : IsNondeg Q)
    (hs : IsFlagSplitting F₀ b wt) (hred : ¬ IsHypPlane (Q.comp (wtSpan b wt 0).subtype))
    {Z : Submodule K V} (hZ : ∀ m ∈ flagLevi (Q := Q) b wt, ∀ z ∈ Z, specP Q m z ∈ Z)
    (hiso : IsTotallyIsotropic Q Z) : Z ⊓ wtSpan b wt 0 = ⊥ := by
  have := Module.Finite.of_basis b
  rw [eq_bot_iff]
  intro v ⟨hvZ, hv0⟩
  by_contra hvne
  have hQ0 : IsNondeg (Q.comp (wtSpan b wt 0).subtype) := isNondeg_comp_wtSpan_zero hQ hs.orth
  obtain ⟨v', u, hv'Q, hvv', hvu, hv'u, huQ⟩ := exists_orth_anisotropic_of_not_isHypPlane hQ0 hred
    (f := ⟨v, hv0⟩) (fun h => hvne (congrArg Subtype.val h)) (hiso v hvZ)
  have hv'Q' : Q (v' : V) = 0 := hv'Q
  have hvv'' : bform Q v (v' : V) = 1 := by simpa [bform_comp_subtype] using hvv'
  have hvu' : bform Q v (u : V) = 0 := by simpa [bform_comp_subtype] using hvu
  have hv'u' : bform Q (v' : V) (u : V) = 0 := by simpa [bform_comp_subtype] using hv'u
  have huQ' : Q (u : V) ≠ 0 := huQ
  set g : GSpin Q := gspinTransvection hQ hv'Q' hv'u'
  have hgM : g ∈ flagLevi (Q := Q) b wt :=
    gspinTransvection_mem_flagLevi hQ hs.orth v'.property (by simp [u.property]) hv'Q' hv'u'
  have hgv : specP Q g v ∈ Z := hZ g hgM v hvZ
  have hb0 : bform Q v (specP Q g v) = 0 := bform_eq_zero_of_isTotallyIsotropic hiso hvZ hgv
  rw [specP_gspinTransvection, bform_comm Q (v' : V) v, hvv'', mul_one,
    bform_comm Q (u : V) v, hvu', mul_zero, zero_smul, sub_zero] at hb0
  simp only [map_sub, map_add, map_smul, bform_eq_zero_of_isTotallyIsotropic hiso hvZ hvZ,
    hvu', hvv'', smul_eq_mul, mul_zero, add_zero, zero_sub, mul_one, neg_eq_zero] at hb0
  exact (mul_eq_zero.1 hb0).elim (two_ne_zero' K) huQ'

/-! ### The weight spaces are determined by the Levi subgroup -/

section SameLevi

variable {F₀' : IsotropicFlag Q} {ι' : Type*} [Fintype ι'] {b' : Basis ι' K V} {wt' : ι' → ℤ}

/-- For two reduced splittings with the same Levi subgroup, every nonzero weight space of nonzero
weight of the first is a weight space of nonzero weight of the second: it is invariant and totally
isotropic, so it meets some `V'_{u'}`, `u' ≠ 0`, and both are irreducible. -/
private theorem exists_wtSpan_eq_of_flagLevi_eq (hQ : IsNondeg Q) (hs : IsFlagSplitting F₀ b wt)
    (hs' : IsFlagSplitting F₀' b' wt') (hred' : ¬ IsHypPlane (Q.comp (wtSpan b' wt' 0).subtype))
    (hτ : ∃ τ : K, τ ≠ 0 ∧ Function.Injective (fun k : ℤ => τ ^ k))
    (h : flagLevi (Q := Q) b' wt' = flagLevi (Q := Q) b wt) {u : ℤ} (hu : u ≠ 0)
    (hne : wtSpan b wt u ≠ ⊥) : ∃ u', u' ≠ 0 ∧ wtSpan b wt u = wtSpan b' wt' u' := by
  have hinv : ∀ m ∈ flagLevi (Q := Q) b' wt', ∀ z ∈ wtSpan b wt u, specP Q m z ∈ wtSpan b wt u :=
    fun m hm => mapsTo_wtSpan_of_mem_flagLevi (h ▸ hm) u
  have hiso : IsTotallyIsotropic Q (wtSpan b wt u) :=
    isTotallyIsotropic_span_of_orth hs.orth fun i hi j hj => by
      simp only [Set.mem_ofPred_eq] at hi hj; omega
  -- some `V'_{u'}`-component `y ≠ 0` of a vector of `V_u`; it lies in `V_u ∩ V'_{u'}`
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨u', hy0⟩ : ∃ u', wtProj b' wt' u' x ≠ 0 := by
    by_contra! h0
    exact hx0 (by rw [← sum_wtProj_eq_self (b := b') (wt := wt') x]; simp [h0])
  have hy := wtProj_mem_of_flagLevi_inv hQ hs' hτ hinv hx u'
  have hy' := wtProj_mem_wtSpan b' wt' u' x
  have hu' : u' ≠ 0 := by
    rintro rfl
    have := inf_wtSpan_zero_eq_bot_of_isTotallyIsotropic hQ hs' hred' hinv hiso
    exact hy0 ((Submodule.mem_bot K).1 (this ▸ ⟨hy, hy'⟩))
  exact ⟨u', hu', le_antisymm
    (wtSpan_le_of_flagLevi_inv hQ hs hu
      (fun m hm => mapsTo_wtSpan_of_mem_flagLevi (h ▸ hm) u') hy' hy hy0)
    (wtSpan_le_of_flagLevi_inv hQ hs' hu' hinv hy hy' hy0)⟩

/-- For two reduced splittings with the same Levi subgroup, `V_0 ⊆ V'_0`: a component of `V_0` in
`V'_{u'}`, `u' ≠ 0`, would lie in `V_0 ∩ V_v` for some `v ≠ 0`. -/
private theorem wtSpan_zero_le_of_flagLevi_eq (hQ : IsNondeg Q) (hs : IsFlagSplitting F₀ b wt)
    (hs' : IsFlagSplitting F₀' b' wt') (hred : ¬ IsHypPlane (Q.comp (wtSpan b wt 0).subtype))
    (hτ : ∃ τ : K, τ ≠ 0 ∧ Function.Injective (fun k : ℤ => τ ^ k))
    (h : flagLevi (Q := Q) b' wt' = flagLevi (Q := Q) b wt) :
    wtSpan b wt 0 ≤ wtSpan b' wt' 0 := by
  intro x hx
  rw [← sum_wtProj_eq_self (b := b') (wt := wt') x]
  refine Submodule.sum_mem _ fun u' _ => ?_
  by_cases hu' : u' = 0
  · exact hu' ▸ wtProj_mem_wtSpan b' wt' u' x
  suffices h0 : wtProj b' wt' u' x = 0 by rw [h0]; exact zero_mem _
  by_contra hy0
  have hy : wtProj b' wt' u' x ∈ wtSpan b wt 0 := wtProj_mem_of_flagLevi_inv hQ hs' hτ
    (fun m hm => mapsTo_wtSpan_of_mem_flagLevi (h ▸ hm) 0) hx u'
  have hy' := wtProj_mem_wtSpan b' wt' u' x
  obtain ⟨v, hv, he⟩ := exists_wtSpan_eq_of_flagLevi_eq hQ hs' hs hred hτ h.symm hu'
    fun hbot => hy0 ((Submodule.mem_bot K).1 (hbot ▸ hy'))
  exact hy0 (Submodule.disjoint_def.1 (disjoint_wtSpan hv) _ (he ▸ hy') hy)

/-- One inclusion of `range_wtSpan_eq_of_flagLevi_eq`. -/
private theorem range_wtSpan_subset_of_flagLevi_eq (hQ : IsNondeg Q) (hs : IsFlagSplitting F₀ b wt)
    (hs' : IsFlagSplitting F₀' b' wt') (hred : ¬ IsHypPlane (Q.comp (wtSpan b wt 0).subtype))
    (hred' : ¬ IsHypPlane (Q.comp (wtSpan b' wt' 0).subtype))
    (hτ : ∃ τ : K, τ ≠ 0 ∧ Function.Injective (fun k : ℤ => τ ^ k))
    (h : flagLevi (Q := Q) b' wt' = flagLevi (Q := Q) b wt) :
    Set.range (wtSpan b wt) ⊆ Set.range (wtSpan b' wt') := by
  rintro _ ⟨u, rfl⟩
  by_cases hne : wtSpan b wt u = ⊥
  · -- a weight that does not occur in `wt'` has weight space `0`
    obtain ⟨u', hu'⟩ := Infinite.exists_notMem_finset (Finset.univ.image wt')
    refine ⟨u', hne ▸ by_contra fun hne' => hu' ?_⟩
    obtain ⟨j, hj⟩ := exists_wt_eq_of_wtSpan_ne_bot hne'
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩
  by_cases hu : u = 0
  · subst hu
    exact ⟨0, le_antisymm (wtSpan_zero_le_of_flagLevi_eq hQ hs' hs hred' hτ h.symm)
      (wtSpan_zero_le_of_flagLevi_eq hQ hs hs' hred hτ h)⟩
  obtain ⟨u', -, hu'⟩ := exists_wtSpan_eq_of_flagLevi_eq hQ hs hs' hred' hτ h hu hne
  exact ⟨u', hu'.symm⟩

/-- **The weight spaces are intrinsic to the Levi subgroup**: two reduced splittings with the same
Levi subgroup have the same weight spaces, up to relabelling the weights. -/
theorem range_wtSpan_eq_of_flagLevi_eq (hQ : IsNondeg Q) (hs : IsFlagSplitting F₀ b wt)
    (hs' : IsFlagSplitting F₀' b' wt') (hred : ¬ IsHypPlane (Q.comp (wtSpan b wt 0).subtype))
    (hred' : ¬ IsHypPlane (Q.comp (wtSpan b' wt' 0).subtype))
    (hτ : ∃ τ : K, τ ≠ 0 ∧ Function.Injective (fun k : ℤ => τ ^ k))
    (h : flagLevi (Q := Q) b' wt' = flagLevi (Q := Q) b wt) :
    Set.range (wtSpan b' wt') = Set.range (wtSpan b wt) :=
  (range_wtSpan_subset_of_flagLevi_eq hQ hs' hs hred' hred hτ h.symm).antisymm
    (range_wtSpan_subset_of_flagLevi_eq hQ hs hs' hred hred' hτ h)

end SameLevi

/-! ### Finitely many flag stabilizers contain a given Levi subgroup -/

/-- **A Levi subgroup has finitely many invariant totally isotropic subspaces**: such a `Z` is
determined by the `V_w`, `w ≠ 0`, that it contains and by `Z ∩ V_0`; the latter is `0` unless `V_0`
is a hyperbolic plane, which has finitely many totally isotropic subspaces. -/
theorem finite_flagLevi_inv_isTotallyIsotropic (hQ : IsNondeg Q) (hs : IsFlagSplitting F₀ b wt)
    (hτ : ∃ τ : K, τ ≠ 0 ∧ Function.Injective (fun k : ℤ => τ ^ k)) :
    {Z : Submodule K V | (∀ m ∈ flagLevi (Q := Q) b wt, ∀ z ∈ Z, specP Q m z ∈ Z) ∧
      IsTotallyIsotropic Q Z}.Finite := by
  classical
  have := Module.Finite.of_basis b
  set 𝒵 := {Z : Submodule K V | (∀ m ∈ flagLevi (Q := Q) b wt, ∀ z ∈ Z, specP Q m z ∈ Z) ∧
    IsTotallyIsotropic Q Z}
  let φ : Submodule K V → Finset ℤ := fun Z => (Finset.univ.image wt).filter (wtSpan b wt · ≤ Z)
  let ψ : Submodule K V → Submodule K (wtSpan b wt 0) := fun Z => Z.comap (wtSpan b wt 0).subtype
  -- the weight-`0` parts form a finite set
  have hψ : (ψ '' 𝒵).Finite := by
    by_cases hred : IsHypPlane (Q.comp (wtSpan b wt 0).subtype)
    · exact (finite_isTotallyIsotropic_of_isHypPlane hred).subset <| by
        rintro _ ⟨Z, hZ, rfl⟩ v hv; exact hZ.2 _ hv
    · refine (Set.finite_singleton ⊥).subset ?_
      rintro _ ⟨Z, hZ, rfl⟩
      refine (Submodule.eq_bot_iff _).2 fun v hv => Subtype.ext ?_
      exact (Submodule.mem_bot K).1
        (inf_wtSpan_zero_eq_bot_of_isTotallyIsotropic hQ hs hred hZ.1 hZ.2 ▸ ⟨hv, v.property⟩)
  -- `Z` is determined by the two parts, as it is the sum of its weight components
  have hle : ∀ Z ∈ 𝒵, ∀ Z' : Submodule K V, φ Z = φ Z' → ψ Z = ψ Z' → Z ≤ Z' := by
    intro Z hZ Z' h1 h2 z hz
    rw [← sum_wtProj_eq_self (b := b) (wt := wt) z]
    refine Submodule.sum_mem _ fun w hw => ?_
    have hzw := wtProj_mem_of_flagLevi_inv hQ hs hτ hZ.1 hz w
    have hzw' := wtProj_mem_wtSpan b wt w z
    by_cases hw0 : w = 0
    · subst hw0
      exact (h2 ▸ hzw : (⟨_, hzw'⟩ : wtSpan b wt 0) ∈ ψ Z')
    by_cases h0 : wtProj b wt w z = 0
    · rw [h0]; exact zero_mem _
    have hmem : w ∈ φ Z :=
      Finset.mem_filter.2 ⟨hw, wtSpan_le_of_flagLevi_inv hQ hs hw0 hZ.1 hzw hzw' h0⟩
    rw [h1] at hmem
    exact (Finset.mem_filter.1 hmem).2 hzw'
  refine Set.Finite.of_injOn (f := fun Z => (φ Z, ψ Z))
    (t := ↑(Finset.univ.image wt).powerset ×ˢ (ψ '' 𝒵))
    (fun Z hZ => ⟨Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)),
      Z, hZ, rfl⟩) (fun Z hZ Z' hZ' he => ?_) ((Finset.finite_toSet _).prod hψ)
  exact le_antisymm (hle Z hZ Z' (congrArg Prod.fst he) (congrArg Prod.snd he))
    (hle Z' hZ' Z (congrArg Prod.fst he).symm (congrArg Prod.snd he).symm)

/-- **Finitely many flag stabilizers contain a given Levi subgroup** `flagLevi b wt`: the members of
such a flag are invariant totally isotropic subspaces
(`finite_flagLevi_inv_isTotallyIsotropic`). -/
theorem finite_flagStab_ge_flagLevi (hQ : IsNondeg Q) (hs : IsFlagSplitting F₀ b wt)
    (hτ : ∃ τ : K, τ ≠ 0 ∧ Function.Injective (fun k : ℤ => τ ^ k)) :
    {S : Subgroup (GSpin Q) | flagLevi (Q := Q) b wt ≤ S ∧
      ∃ F' : IsotropicFlag Q, S = flagStab F'}.Finite := by
  have := Module.Finite.of_basis b
  -- the stabilizer of a flag is the common stabilizer of the set of its members
  let σ : Set (Submodule K V) → Set (GSpin Q) := fun R => {g | ∀ Z ∈ R, ∀ z ∈ Z, specP Q g z ∈ Z}
  refine Set.Finite.of_finite_image (f := ((↑) : Subgroup (GSpin Q) → Set (GSpin Q)))
    (((finite_flagLevi_inv_isTotallyIsotropic hQ hs hτ).finite_subsets.image σ).subset ?_)
    SetLike.coe_injective.injOn
  rintro _ ⟨_, ⟨hle, F', rfl⟩, rfl⟩
  refine ⟨Set.range F'.sub, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨fun m hm z hz => flagStab_mapsTo (hle hm) i hz, F'.isotropic i⟩
  · ext g
    simp only [σ, Set.forall_mem_range, Set.mem_ofPred_eq, SetLike.mem_coe, mem_flagStab_iff]

omit [Invertible (2 : K)] [Fintype ι] in
/-- `wtProj b wt w` vanishes on `⨆ u ∈ T, wtSpan b wt u` when `w ∉ T`. -/
private theorem wtProj_eq_zero_of_mem_biSup {T : Finset ℤ} {w : ℤ} (hw : w ∉ T)
    {v : V} (hv : v ∈ ⨆ u ∈ T, wtSpan b wt u) : wtProj b wt w v = 0 := by
  have hle_ker : (⨆ u ∈ T, wtSpan b wt u) ≤ LinearMap.ker (wtProj b wt w) :=
    iSup₂_le fun u hu => Submodule.span_le.2 (by
      rintro _ ⟨i, hi, rfl⟩
      simp only [Set.mem_ofPred_eq] at hi
      change wtProj b wt w (b i) = 0
      rw [wtProj_basis, hi, ite_eq_right (fun h : u = w => hw (h ▸ hu))])
  exact LinearMap.mem_ker.1 (hle_ker hv)

/-- Building a relabelled grading `wt'` from an ordered choice of one weight from each opposite
nonzero weight pair `{w, -w}` of `(b, wt)`. -/
private theorem exists_isWtGrading_of_signedList (hQ : IsNondeg Q) (hs : IsFlagSplitting F₀ b wt)
    (s : Fin F₀.len → ℤ)
    (hs_mem : ∀ j, s j ∈ Finset.univ.image wt)
    (hs_ne0 : ∀ j, s j ≠ 0)
    (hs_inj : Function.Injective s)
    (hs_no_neg : ∀ j₁ j₂, s j₁ ≠ -s j₂)
    (hs_cov : ∀ i : ι, wt i ≠ 0 → ∃ j, wt i = s j ∨ wt i = -s j) :
    ∃ (wt' : ι → ℤ) (hg' : IsWtGrading Q b wt' F₀.len),
      (∀ u, ∃ u', wtSpan b wt u = wtSpan b wt' u') ∧
      (∀ u', ∃ u, wtSpan b wt' u' = wtSpan b wt u) ∧
      wtSpan b wt' 0 = wtSpan b wt 0 ∧
      ∀ k : Fin ((hg'.flag hQ).len + 1), (hg'.flag hQ).sub k =
        ⨆ (j : Fin F₀.len) (_ : (j : ℕ) < k), wtSpan b wt (s j) := by
  classical
  -- Step 1: define the odd relabelling `σ : ℤ → ℤ` sending `s j ↦ len - j` and `-s j ↦ -(len - j)`.
  let σ : ℤ → ℤ := fun w =>
    if h1 : ∃ j : Fin F₀.len, w = s j then (F₀.len : ℤ) - h1.choose
    else if h2 : ∃ j : Fin F₀.len, w = -s j then -((F₀.len : ℤ) - h2.choose)
    else 0
  have hσ_pos : ∀ j : Fin F₀.len, σ (s j) = (F₀.len : ℤ) - j := fun j => by
    have h1 : ∃ j' : Fin F₀.len, s j = s j' := ⟨j, rfl⟩
    simp only [σ, dite_eq_left_of_eq_true (eq_true h1)]
    congr 2
    exact congrArg Fin.val (hs_inj h1.choose_spec).symm
  have hσ_neg : ∀ j : Fin F₀.len, σ (-s j) = -((F₀.len : ℤ) - j) := fun j => by
    have h1 : ¬ ∃ j' : Fin F₀.len, -s j = s j' := by
      rintro ⟨j', hj'⟩; exact hs_no_neg j' j hj'.symm
    have h2 : ∃ j' : Fin F₀.len, -s j = -s j' := ⟨j, rfl⟩
    simp only [σ, dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
    congr 3
    exact congrArg Fin.val (hs_inj (neg_inj.1 h2.choose_spec)).symm
  have hσ_zero : σ 0 = 0 := by
    have h1 : ¬ ∃ j : Fin F₀.len, (0 : ℤ) = s j := by rintro ⟨j, hj⟩; exact hs_ne0 j hj.symm
    have h2 : ¬ ∃ j : Fin F₀.len, (0 : ℤ) = -s j := by
      rintro ⟨j, hj⟩; exact hs_ne0 j (by omega)
    simp only [σ, dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
  have hσ_odd : ∀ w : ℤ, σ (-w) = -σ w := fun w => by
    by_cases h1 : ∃ j : Fin F₀.len, w = s j
    · obtain ⟨j, rfl⟩ := h1; rw [hσ_neg, hσ_pos]
    · by_cases h2 : ∃ j : Fin F₀.len, w = -s j
      · obtain ⟨j, rfl⟩ := h2; rw [neg_neg, hσ_pos, hσ_neg, neg_neg]
      · have hn1 : ¬ ∃ j : Fin F₀.len, -w = s j := by rintro ⟨j, hj⟩; exact h2 ⟨j, by omega⟩
        have hn2 : ¬ ∃ j : Fin F₀.len, -w = -s j := by rintro ⟨j, hj⟩; exact h1 ⟨j, by omega⟩
        simp only [σ, dite_eq_right_of_eq_false (eq_false h1),
          dite_eq_right_of_eq_false (eq_false h2),
          dite_eq_right_of_eq_false (eq_false hn1),
          dite_eq_right_of_eq_false (eq_false hn2), neg_zero]
  set wt' : ι → ℤ := fun i => σ (wt i)
  -- Step 2: `σ` is injective on `wt` and preserves weight `0`.
  have hσ_inj_wt : ∀ i₁ i₂ : ι, wt' i₁ = wt' i₂ → wt i₁ = wt i₂ := by
    intro i₁ i₂ he
    by_cases h1 : wt i₁ = 0 <;> by_cases h2 : wt i₂ = 0
    · rw [h1, h2]
    · obtain ⟨j₂, hj₂ | hj₂⟩ := hs_cov i₂ h2
      · simp only [wt', h1, hσ_zero, hj₂, hσ_pos] at he; omega
      · simp only [wt', h1, hσ_zero, hj₂, hσ_neg] at he; omega
    · obtain ⟨j₁, hj₁ | hj₁⟩ := hs_cov i₁ h1
      · simp only [wt', h2, hσ_zero, hj₁, hσ_pos] at he; omega
      · simp only [wt', h2, hσ_zero, hj₁, hσ_neg] at he; omega
    · obtain ⟨j₁, hj₁ | hj₁⟩ := hs_cov i₁ h1 <;> obtain ⟨j₂, hj₂ | hj₂⟩ := hs_cov i₂ h2
      · simp only [wt', hj₁, hj₂, hσ_pos] at he
        rw [hj₁, hj₂, (Fin.ext (by omega) : j₁ = j₂)]
      · simp only [wt', hj₁, hj₂, hσ_pos, hσ_neg] at he; omega
      · simp only [wt', hj₁, hj₂, hσ_pos, hσ_neg] at he; omega
      · simp only [wt', hj₁, hj₂, hσ_neg] at he
        rw [hj₁, hj₂, (Fin.ext (by omega) : j₁ = j₂)]
  have hwt'_zero : ∀ i : ι, wt' i = 0 ↔ wt i = 0 := fun i => by
    constructor
    · intro h0
      by_contra hne
      obtain ⟨j, hj | hj⟩ := hs_cov i hne
      · simp only [wt', hj, hσ_pos] at h0; omega
      · simp only [wt', hj, hσ_neg] at h0; omega
    · intro h0; simp only [wt', h0, hσ_zero]
  -- Step 3: verify `IsWtGrading Q b wt' F₀.len`.
  have hg' : IsWtGrading Q b wt' F₀.len :=
    { orth := fun i j h => hs.orth i j fun h0 => h (by
        have hj : wt j = -wt i := by omega
        simp only [wt', hj, hσ_odd, add_neg_cancel])
      sum_wt := by
        have hfib : ∑ i : ι, wt' i =
            ∑ w ∈ Finset.univ.image wt, (Finset.univ.filter (fun i => wt i = w)).card * σ w := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := wt) (fun i _ => Finset.mem_image_of_mem _
            (Finset.mem_univ i))]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hc : ∑ i ∈ Finset.univ.filter (fun i => wt i = w), wt' i =
              ∑ _ ∈ Finset.univ.filter (fun i => wt i = w), σ w :=
            Finset.sum_congr rfl fun i hi => by simp only [wt', (Finset.mem_filter.1 hi).2]
          rw [hc, Finset.sum_const, nsmul_eq_mul]
        rw [hfib]
        have hsub : Finset.univ.image wt ⊆ Finset.Icc (-(F₀.len : ℤ)) F₀.len := by
          intro w hw
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
          exact Finset.mem_Icc.2 ⟨hs.neg_len_le i, hs.wt_le i⟩
        rw [Finset.sum_subset hsub (fun w _ hw => by
          have : Finset.univ.filter (fun i => wt i = w) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro i _ hi
            exact hw (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)
          rw [this, Finset.card_empty, Nat.cast_zero, zero_mul])]
        have hpair : ∑ w ∈ Finset.Icc (-(F₀.len : ℤ)) F₀.len,
            ((Finset.univ.filter (fun i => wt i = w)).card : ℤ) * σ w =
          ∑ w ∈ Finset.Icc (-(F₀.len : ℤ)) F₀.len,
            ((Finset.univ.filter (fun i => wt i = -w)).card : ℤ) * σ (-w) := by
          refine Finset.sum_bij (fun w _ => -w) (fun w hw => ?_) (fun _ _ _ _ h => neg_inj.1 h)
            (fun w hw => ⟨-w, ?_, neg_neg w⟩) (fun w _ => by rw [neg_neg])
          · rw [Finset.mem_Icc] at hw ⊢; omega
          · rw [Finset.mem_Icc] at hw ⊢; omega
        have hneg : ∑ w ∈ Finset.Icc (-(F₀.len : ℤ)) F₀.len,
            ((Finset.univ.filter (fun i => wt i = -w)).card : ℤ) * σ (-w) =
          -(∑ w ∈ Finset.Icc (-(F₀.len : ℤ)) F₀.len,
            ((Finset.univ.filter (fun i => wt i = w)).card : ℤ) * σ w) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hc := hs.card_wt_neg hQ w
          rw [Fintype.card_subtype, Fintype.card_subtype] at hc
          rw [hc, hσ_odd, mul_neg]
        linarith
      wt_le := fun i => by
        by_cases h0 : wt i = 0
        · simp [wt', h0, hσ_zero]
        · obtain ⟨j, hj | hj⟩ := hs_cov i h0
          · simp only [wt', hj, hσ_pos]; omega
          · simp only [wt', hj, hσ_neg]; omega
      exists_wt_eq := fun w hw1 hw2 => by
        let j : Fin F₀.len := ⟨(F₀.len - w).toNat, by omega⟩
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hs_mem j)
        refine ⟨i, ?_⟩
        simp only [wt', hi, hσ_pos, j]
        omega }
  -- Step 4: match weight spaces and the flag steps of `hg'.flag hQ`.
  have hwtSpan_eq : ∀ i : ι, wtSpan b wt' (wt' i) = wtSpan b wt (wt i) := fun i => by
    simp only [wtSpan]
    congr 2; ext k; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => hσ_inj_wt k i h, fun h => by simp only [wt', h]⟩
  refine ⟨wt', hg', ?_, ?_, ?_, ?_⟩
  · intro u
    by_cases hu : ∃ i, wt i = u
    · obtain ⟨i, rfl⟩ := hu
      exact ⟨wt' i, (hwtSpan_eq i).symm⟩
    · push Not at hu
      refine ⟨(F₀.len : ℤ) + 1, ?_⟩
      have h1 : wtSpan b wt u = ⊥ := by
        rw [wtSpan, Submodule.span_eq_bot]; rintro _ ⟨i, hi, rfl⟩; exact (hu i hi).elim
      have h2 : wtSpan b wt' ((F₀.len : ℤ) + 1) = ⊥ := by
        rw [wtSpan, Submodule.span_eq_bot]; rintro _ ⟨i, hi, rfl⟩
        have := hg'.wt_le i; simp only [Set.mem_ofPred_eq] at hi; omega
      rw [h1, h2]
  · intro u'
    by_cases hu' : ∃ i, wt' i = u'
    · obtain ⟨i, rfl⟩ := hu'
      exact ⟨wt i, hwtSpan_eq i⟩
    · push Not at hu'
      refine ⟨(F₀.len : ℤ) + 1, ?_⟩
      have h1 : wtSpan b wt' u' = ⊥ := by
        rw [wtSpan, Submodule.span_eq_bot]; rintro _ ⟨i, hi, rfl⟩; exact (hu' i hi).elim
      have h2 : wtSpan b wt ((F₀.len : ℤ) + 1) = ⊥ := by
        rw [wtSpan, Submodule.span_eq_bot]; rintro _ ⟨i, hi, rfl⟩
        have := hs.wt_le i; simp only [Set.mem_ofPred_eq] at hi; omega
      rw [h1, h2]
  · simp only [wtSpan]
    congr 2; ext i; exact hwt'_zero i
  · intro k
    rw [hg'.flag_sub]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simp only [Set.mem_ofPred_eq] at hi
      have hpos : 1 ≤ wt' i := by have := k.isLt; change (k : ℕ) < F₀.len + 1 at this; omega
      have hne0 : wt i ≠ 0 := fun h0 => by have := (hwt'_zero i).2 h0; omega
      obtain ⟨j, hj | hj⟩ := hs_cov i hne0
      · simp only [wt', hj, hσ_pos] at hi
        have hjk : (j : ℕ) < k := by omega
        exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hjk
          (hj ▸ basis_mem_wtSpan i))
      · simp only [wt', hj, hσ_neg] at hpos; omega
    · refine iSup₂_le fun j hj => Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      have hi' : wt i = s j := hi
      refine Submodule.subset_span ⟨i, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, wt', hi', hσ_pos]
      omega

/-- Extract the ordered sequence `s : Fin F'.len → ℤ` of nonzero weights added at each step of `F'`
when `M₀ = flagLevi b wt` is a Levi subgroup of `flagStab F'`. -/
private theorem exists_stepSeq_of_isLevi (hQ : IsNondeg Q) (hs : IsFlagSplitting F₀ b wt)
    (hred : ¬ IsHypPlane (Q.comp (wtSpan b wt 0).subtype))
    (hτ : ∃ τ : K, τ ≠ 0 ∧ Function.Injective (fun k : ℤ => τ ^ k))
    (F' : IsotropicFlag Q) (hle : flagLevi (Q := Q) b wt ≤ flagStab F')
    (hmul : ∀ p ∈ flagStab F', ∃ m ∈ flagLevi (Q := Q) b wt, ∃ u ∈ flagUnip F', p = m * u) :
    ∃ s : Fin F'.len → ℤ,
      (∀ j, s j ∈ Finset.univ.image wt) ∧
      (∀ j, s j ≠ 0) ∧
      Function.Injective s ∧
      (∀ j₁ j₂, s j₁ ≠ -s j₂) ∧
      ∀ k : Fin (F'.len + 1),
        F'.sub k = ⨆ w ∈ (Finset.univ.filter (fun j : Fin F'.len => (j : ℕ) < k)).image s,
          wtSpan b wt w := by
  classical
  have := Module.Finite.of_basis b
  set M₀ := flagLevi (Q := Q) b wt
  -- Step 1: each step `F'.sub k` is a direct sum of nonzero weight spaces `S k`.
  let S : Fin (F'.len + 1) → Finset ℤ := fun k =>
    (Finset.univ.image wt).filter (fun w => w ≠ 0 ∧ wtSpan b wt w ≤ F'.sub k)
  have hinv : ∀ k, ∀ m ∈ M₀, ∀ v ∈ F'.sub k, specP Q m v ∈ F'.sub k := fun k m hm v hv =>
    flagStab_mapsTo (hle hm) k hv
  have hsub_eq : ∀ k, F'.sub k = ⨆ w ∈ S k, wtSpan b wt w := by
    intro k
    apply le_antisymm
    · intro v hv
      rw [← sum_wtProj_eq_self (b := b) (wt := wt) v]
      refine Submodule.sum_mem _ fun w hw => ?_
      have hpw : wtProj b wt w v ∈ F'.sub k :=
        wtProj_mem_of_flagLevi_inv hQ hs hτ (hinv k) hv w
      have hpw_wt : wtProj b wt w v ∈ wtSpan b wt w :=
        isHomog_iff_mem_wtSpan.1 ((isHomog_iff_wtProj _ _).2 (by
          have := congr($(wtProj_comp_self (b := b) (wt := wt) w) v)
          simpa using this))
      by_cases h0 : wtProj b wt w v = 0
      · rw [h0]; exact Submodule.zero_mem _
      · have hwne0 : w ≠ 0 := by
          rintro rfl
          have := inf_wtSpan_zero_eq_bot_of_isTotallyIsotropic hQ hs hred (hinv k) (F'.isotropic k)
          have hmem : wtProj b wt 0 v ∈ F'.sub k ⊓ wtSpan b wt 0 := ⟨hpw, hpw_wt⟩
          rw [this, Submodule.mem_bot] at hmem
          exact h0 hmem
        have hwle : wtSpan b wt w ≤ F'.sub k :=
          wtSpan_le_of_flagLevi_inv hQ hs hwne0 (hinv k) hpw hpw_wt h0
        have hwS : w ∈ S k := Finset.mem_filter.2 ⟨hw, hwne0, hwle⟩
        exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hwS hpw_wt)
    · exact iSup₂_le fun w hw => (Finset.mem_filter.1 hw).2.2
  -- Step 2: `S` is strictly increasing, starts empty, and never contains opposite weights.
  have hS_zero : S 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨hwim, -, hwle⟩ := Finset.mem_filter.1 hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hwim
    have := hwle (basis_mem_wtSpan i)
    rw [F'.sub_zero, Submodule.mem_bot] at this
    exact b.ne_zero i this
  have hS_mono : ∀ {k₁ k₂}, k₁ ≤ k₂ → S k₁ ⊆ S k₂ := fun h w hw => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_filter.2 ⟨h1, h2, h3.trans (F'.strictMono.monotone h)⟩
  have hS_smono : ∀ {k₁ k₂}, k₁ < k₂ → S k₁ ⊂ S k₂ := fun {k₁ k₂} h => by
    refine Finset.ssubset_iff_subset_ne.2 ⟨hS_mono h.le, fun heq => ?_⟩
    have := F'.strictMono h
    rw [hsub_eq k₁, hsub_eq k₂, heq] at this
    exact lt_irrefl _ this
  have hS_no_neg : ∀ k {w}, w ∈ S k → -w ∉ S k := by
    intro k w hw hnw
    obtain ⟨hwim, -, hwle⟩ := Finset.mem_filter.1 hw
    obtain ⟨-, -, hnwle⟩ := Finset.mem_filter.1 hnw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hwim
    obtain ⟨j, hj, hne⟩ := exists_bform_ne_of_orth hQ hs.orth i
    have hbi : b i ∈ F'.sub k := hwle (basis_mem_wtSpan i)
    have hbj : b j ∈ F'.sub k := hnwle (hj ▸ basis_mem_wtSpan j)
    exact hne (bform_eq_zero_of_isTotallyIsotropic (F'.isotropic k) hbi hbj)
  -- Step 3: each step adds a single weight (`(S k.succ \ S k.castSucc).card = 1`); otherwise
  -- a transvection between two weights in the same step would contradict `flagStab = M₀ · U'`.
  have hstep_card : ∀ k : Fin F'.len, (S k.succ \ S k.castSucc).card = 1 := by
    intro k
    have hss : S k.castSucc ⊂ S k.succ := hS_smono (Fin.castSucc_lt_succ (i := k))
    have hpos : 0 < (S k.succ \ S k.castSucc).card :=
      Finset.card_pos.2 (Finset.sdiff_nonempty.2 (Finset.not_subset.2
        (Finset.exists_of_ssubset hss)))
    by_contra hne1
    have hge2 : 1 < (S k.succ \ S k.castSucc).card := by omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.1 hge2
    obtain ⟨hw₁s, hw₁ns⟩ := Finset.mem_sdiff.1 hw₁
    obtain ⟨hw₂s, hw₂ns⟩ := Finset.mem_sdiff.1 hw₂
    obtain ⟨hw₁im, hw₁ne0, hw₁le⟩ := Finset.mem_filter.1 hw₁s
    obtain ⟨hw₂im, hw₂ne0, hw₂le⟩ := Finset.mem_filter.1 hw₂s
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.1 hw₁im
    obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.1 hw₂im
    set x₁ : V := b i₁
    set x₂ : V := b i₂
    obtain ⟨e₂, he₂w, hx₂e₂⟩ := exists_dual_eq_one hQ hs (basis_mem_wtSpan i₂) (b.ne_zero i₂)
    have hQe₂ : Q e₂ = 0 := by
      rw [← QuadraticMap.associated_eq_self_apply K Q]
      exact bform_eq_zero_of_mem_wtSpan hs.orth he₂w he₂w (by omega)
    have hQx₁ : Q x₁ = 0 := by
      rw [← QuadraticMap.associated_eq_self_apply K Q]
      exact hs.orth i₁ i₁ (by omega)
    have he₂x₁ : bform Q e₂ x₁ = 0 :=
      bform_eq_zero_of_mem_wtSpan hs.orth he₂w (basis_mem_wtSpan i₁) (by omega)
    set g : GSpin Q := gspinTransvection hQ hQe₂ he₂x₁
    have hgP : g ∈ flagStab F' := by
      rw [mem_flagStab_iff]
      intro j
      have hmap : F'.sub j ≤ (F'.sub j).comap (specP Q g : V →ₗ[K] V) := by
        conv_lhs => rw [hsub_eq j]
        refine iSup₂_le fun w hw => Submodule.span_le.2 ?_
        rintro _ ⟨i, hi, rfl⟩
        simp only [Set.mem_ofPred_eq] at hi
        change specP Q g (b i) ∈ F'.sub j
        rw [specP_gspinTransvection, hQx₁, mul_zero, zero_mul, zero_smul, sub_zero]
        have hbi : b i ∈ F'.sub j := (Finset.mem_filter.1 hw).2.2 (hi ▸ basis_mem_wtSpan i)
        have hx₁bi : bform Q x₁ (b i) = 0 := by
          refine hs.orth i₁ i fun hsum => ?_
          have hnw : -wt i₁ = w := by omega
          by_cases hjk : k.succ ≤ j
          · exact hS_no_neg j (hS_mono hjk hw₁s) (hnw.symm ▸ hw)
          · exact hS_no_neg k.succ hw₁s (hS_mono (le_of_not_ge hjk) (hnw.symm ▸ hw))
        rw [hx₁bi, mul_zero, zero_smul, sub_zero]
        refine (F'.sub j).add_mem hbi ?_
        by_cases hwi₂ : w = wt i₂
        · have hkj : k.succ ≤ j := by
            by_contra hlt
            have hle' : j ≤ k.castSucc := Fin.le_castSucc_iff.2 (not_le.1 hlt)
            exact hw₂ns (hS_mono hle' (hwi₂ ▸ hw))
          exact (F'.sub j).smul_mem _ (F'.strictMono.monotone hkj (hw₁le (basis_mem_wtSpan i₁)))
        · have he₂bi : bform Q e₂ (b i) = 0 :=
            bform_eq_zero_of_mem_wtSpan hs.orth he₂w (basis_mem_wtSpan i) (by omega)
          rw [he₂bi, mul_zero, zero_smul]
          exact (F'.sub j).zero_mem
      exact fun v hv => hmap hv
    obtain ⟨m, hmM, u, huU, hge⟩ := hmul g hgP
    have hgx₂ : specP Q g x₂ = x₂ + (2 : K) • x₁ := by
      rw [specP_gspinTransvection, hQx₁, mul_zero, zero_mul, zero_smul, sub_zero,
        bform_comm Q e₂ x₂, hx₂e₂, mul_one]
      have hx₁x₂ : bform Q x₁ x₂ = 0 := hs.orth i₁ i₂ fun hsum =>
        hS_no_neg k.succ hw₁s (show -wt i₁ ∈ S k.succ by rwa [show -wt i₁ = wt i₂ by omega])
      rw [hx₁x₂, mul_zero, zero_smul, sub_zero]
    have hux₂ : specP Q u x₂ - x₂ ∈ F'.sub k.castSucc :=
      huU.2.1 k x₂ (hw₂le (basis_mem_wtSpan i₂))
    have hgx₂' : specP Q g x₂ = specP Q m x₂ + specP Q m (specP Q u x₂ - x₂) := by
      rw [hge, specP_mul_apply, map_sub, add_sub_cancel]
    have hproj1 : wtProj b wt (wt i₁) (specP Q g x₂) = (2 : K) • x₁ := by
      rw [hgx₂, map_add, map_smul, wtProj_basis, ite_eq_right (Ne.symm hw12), zero_add,
        wtProj_basis, ite_eq_left rfl]
    have hproj2 : wtProj b wt (wt i₁) (specP Q g x₂) = 0 := by
      rw [hgx₂', map_add]
      have hm1 : wtProj b wt (wt i₁) (specP Q m x₂) = 0 := by
        have hmx₂ : specP Q m x₂ ∈ wtSpan b wt (wt i₂) :=
          isHomog_iff_mem_wtSpan.1 (mem_flagLevi_iff.1 hmM i₂)
        rw [wtProj_apply_of_mem_wtSpan hmx₂, ite_eq_right (Ne.symm hw12)]
      have hm2 : wtProj b wt (wt i₁) (specP Q m (specP Q u x₂ - x₂)) = 0 :=
        wtProj_eq_zero_of_mem_biSup hw₁ns (hsub_eq k.castSucc ▸ hinv k.castSucc m hmM _ hux₂)
      rw [hm1, hm2, add_zero]
    rw [hproj1] at hproj2
    exact b.ne_zero i₁ ((smul_eq_zero.1 hproj2).resolve_left (two_ne_zero' K))
  -- Step 4: read off the injective sequence `s : Fin F'.len → ℤ` of added weights.
  let s : Fin F'.len → ℤ := fun k => (Finset.card_eq_one.1 (hstep_card k)).choose
  have hs_spec : ∀ k : Fin F'.len, S k.succ \ S k.castSucc = {s k} :=
    fun k => (Finset.card_eq_one.1 (hstep_card k)).choose_spec
  have hs_mem_succ : ∀ k : Fin F'.len, s k ∈ S k.succ := fun k =>
    (Finset.mem_sdiff.1 ((hs_spec k).symm ▸ Finset.mem_singleton_self (s k))).1
  have hs_not_cast : ∀ k : Fin F'.len, s k ∉ S k.castSucc := fun k =>
    (Finset.mem_sdiff.1 ((hs_spec k).symm ▸ Finset.mem_singleton_self (s k))).2
  have hS_eq_image : ∀ k : Fin (F'.len + 1),
      S k = (Finset.univ.filter (fun j : Fin F'.len => (j : ℕ) < k)).image s := by
    intro k
    induction k using Fin.induction with
    | zero => rw [hS_zero]; ext w; simp
    | succ k ih =>
      have hss : S k.castSucc ⊆ S k.succ := hS_mono (Fin.castSucc_lt_succ (i := k)).le
      have hunion : S k.succ = S k.castSucc ∪ {s k} := by
        rw [← hs_spec k, Finset.union_sdiff_of_subset hss]
      rw [hunion, ih]
      ext w
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ]
      constructor
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, by omega, rfl⟩
        · exact ⟨k, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heq
        · exact Or.inl ⟨j, hlt, rfl⟩
        · exact Or.inr (congrArg s (Fin.ext heq))
  have hs_inj : Function.Injective s := by
    intro k₁ k₂ he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hs_not_cast k₂ (he ▸ hS_mono (Fin.succ_le_castSucc_iff.2 hlt) (hs_mem_succ k₁))
    · exact hs_not_cast k₁ (he.symm ▸ hS_mono (Fin.succ_le_castSucc_iff.2 hgt) (hs_mem_succ k₂))
  have hs_mem_top : ∀ k : Fin F'.len, s k ∈ S (Fin.last F'.len) := fun k =>
    hS_mono (Fin.le_last _) (hs_mem_succ k)
  exact ⟨s, fun j => (Finset.mem_filter.1 (hs_mem_top j)).1,
    fun j => (Finset.mem_filter.1 (hs_mem_top j)).2.1, hs_inj,
    fun j₁ j₂ he => hS_no_neg (Fin.last F'.len) (hs_mem_top j₂) (he ▸ hs_mem_top j₁),
    fun k => by rw [hsub_eq k, hS_eq_image k]⟩

omit [Invertible (2 : K)] in
/-- Two isotropic flags with the same length and the same members along `finCongr` are equal. -/
private theorem isotropicFlag_eq_of_sub_eq {F₁ F₂ : IsotropicFlag Q} (hlen : F₁.len = F₂.len)
    (hsub : ∀ k : Fin (F₁.len + 1), F₁.sub k = F₂.sub (finCongr (by rw [hlen]) k)) :
    F₁ = F₂ := by
  cases F₁; cases F₂
  dsimp only at hlen hsub
  subst hlen
  congr
  funext k
  exact hsub k

/-- When `s : Fin F'.len → ℤ` already covers every nonzero weight pair `{w, -w}`, `F'` itself
is the flag of a relabelled grading `wt'` of length `F₀.len`. -/
private theorem exists_isWtGrading_of_fullStepSeq (hQ : IsNondeg Q) (hs : IsFlagSplitting F₀ b wt)
    (F' : IsotropicFlag Q) (s : Fin F'.len → ℤ)
    (hs_mem : ∀ j, s j ∈ Finset.univ.image wt) (hs_ne0 : ∀ j, s j ≠ 0)
    (hs_inj : Function.Injective s) (hs_no_neg : ∀ j₁ j₂, s j₁ ≠ -s j₂)
    (hsub : ∀ k : Fin (F'.len + 1),
      F'.sub k = ⨆ w ∈ (Finset.univ.filter (fun j : Fin F'.len => (j : ℕ) < k)).image s,
        wtSpan b wt w)
    (hcov : ∀ i : ι, wt i ≠ 0 → ∃ j : Fin F'.len, wt i = s j ∨ wt i = -s j) :
    ∃ (wt' : ι → ℤ) (hg' : IsWtGrading Q b wt' F₀.len),
      (∀ u, ∃ u', wtSpan b wt u = wtSpan b wt' u') ∧
      (∀ u', ∃ u, wtSpan b wt' u' = wtSpan b wt u) ∧
      wtSpan b wt' 0 = wtSpan b wt 0 ∧
      flagStab (hg'.flag hQ) = flagStab F' ∧
      flagUnip (hg'.flag hQ) = flagUnip F' := by
  classical
  -- Step 1: bijection `j ↦ |s j| - 1` proves `F'.len = F₀.len`.
  have hlen : F'.len = F₀.len := by
    let f : Fin F'.len → Fin F₀.len := fun j =>
      ⟨(Int.natAbs (s j)) - 1, by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hs_mem j)
        have h1 := hs.wt_le i
        have h2 := hs.neg_len_le i
        have hne := hs_ne0 j
        omega⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun j₁ j₂ h => ?_, fun m => ?_⟩
      · have habs : (s j₁).natAbs = (s j₂).natAbs := by
          have ha1 : 0 < (s j₁).natAbs := Int.natAbs_pos.2 (hs_ne0 j₁)
          have ha2 : 0 < (s j₂).natAbs := Int.natAbs_pos.2 (hs_ne0 j₂)
          have := congrArg Fin.val h
          simp only [f] at this
          omega
        rcases Int.natAbs_eq_natAbs_iff.1 habs with heq | hneg
        · exact hs_inj heq
        · exact absurd hneg (hs_no_neg j₁ j₂)
      · obtain ⟨i, hi⟩ := hs.exists_wt_eq (w := (m : ℤ) + 1) (by omega) (by have := m.isLt; omega)
        obtain ⟨j, hj | hj⟩ := hcov i (by omega)
        · refine ⟨j, Fin.ext ?_⟩; simp only [f, ← hj, hi]; omega
        · refine ⟨j, Fin.ext ?_⟩; simp only [f]; omega
    exact (Fintype.card_of_bijective hf_bij).symm.trans (by simp) |>.symm.trans (by simp)
  -- Step 2: relabel via `exists_isWtGrading_of_signedList` and identify `hg'.flag hQ = F'`.
  let eFin : Fin F₀.len ≃ Fin F'.len := finCongr hlen.symm
  obtain ⟨wt', hg', h1, h2, h0, hflag⟩ := exists_isWtGrading_of_signedList hQ hs (s ∘ eFin)
    (fun j => hs_mem (eFin j)) (fun j => hs_ne0 (eFin j)) (hs_inj.comp eFin.injective)
    (fun j₁ j₂ => hs_no_neg (eFin j₁) (eFin j₂)) fun i hi => by
      obtain ⟨j, hj⟩ := hcov i hi
      exact ⟨eFin.symm j, by simpa using hj⟩
  set F'' := hg'.flag hQ
  have hF''_len : F''.len = F'.len := hlen.symm
  let eFin1 : Fin (F''.len + 1) ≃ Fin (F'.len + 1) := finCongr (by rw [hF''_len])
  have hF_sub : ∀ k : Fin (F''.len + 1), F''.sub k = F'.sub (eFin1 k) := by
    intro k
    rw [hflag k, hsub]
    apply le_antisymm
    · refine iSup₂_le fun j hj => ?_
      have hmem : s (eFin j) ∈
          (Finset.univ.filter (fun j' : Fin F'.len => (j' : ℕ) < (eFin1 k : ℕ))).image s :=
        Finset.mem_image.2 ⟨eFin j,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [eFin, eFin1] using hj⟩, rfl⟩
      exact le_iSup₂_of_le (s (eFin j)) hmem le_rfl
    · refine iSup₂_le fun w hw => ?_
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hw
      have hjlt : (eFin.symm j' : ℕ) < k := by
        simpa [eFin, eFin1] using (Finset.mem_filter.1 hj').2
      exact le_iSup₂_of_le (eFin.symm j') hjlt (by simp)
  have hFeq : F'' = F' := isotropicFlag_eq_of_sub_eq hF''_len hF_sub
  exact ⟨wt', hg', h1, h2, h0, hFeq ▸ rfl, hFeq ▸ rfl⟩

/-- Helper: when `F''` refines `F'` by appending a single weight space `wtSpan b wt w₀ ⊥ F'.top`
and `flagLevi b wt` is a Levi subgroup of `flagStab F'`, the stabilizer and unipotent radical
agree (`flagStab F'' = flagStab F'` and `flagUnip F'' = flagUnip F'`). -/
private theorem flagStab_and_flagUnip_eq_of_snoc (hQ : IsNondeg Q)
    {wt' : ι → ℤ} (hg' : IsWtGrading Q b wt' F₀.len)
    (h1 : ∀ u, ∃ u', wtSpan b wt u = wtSpan b wt' u')
    (h2 : ∀ u', ∃ u, wtSpan b wt' u' = wtSpan b wt u)
    {F' : IsotropicFlag Q} (hle : flagLevi (Q := Q) b wt ≤ flagStab F')
    (hmul : ∀ p ∈ flagStab F', ∃ m ∈ flagLevi (Q := Q) b wt, ∃ u ∈ flagUnip F', p = m * u)
    {w₀ : ℤ} (hw₀_orth : wtSpan b wt w₀ ≤ (bform Q).orthogonal F'.top)
    (hF''_len : (hg'.flag hQ).len = F'.len + 1)
    (hF''_cast : ∀ k : Fin (F'.len + 1),
      (hg'.flag hQ).sub (finCongr (by rw [hF''_len]) k.castSucc) = F'.sub k)
    (hF''_top : (hg'.flag hQ).top = F'.top ⊔ wtSpan b wt w₀) :
    flagStab (hg'.flag hQ) = flagStab F' ∧ flagUnip (hg'.flag hQ) = flagUnip F' := by
  have := Module.Finite.of_basis b
  set F'' := hg'.flag hQ
  let eFin1 : Fin (F'.len + 1 + 1) ≃ Fin (F''.len + 1) := finCongr (by rw [hF''_len])
  -- Step 1: `flagStab F'' = flagStab F'`, using `flagStab F' = M₀ · U'` on the new top step.
  have hstab : flagStab F'' = flagStab F' := by
    apply le_antisymm
    · intro g hg k
      have := hg (eFin1 k.castSucc)
      rwa [hF''_cast k] at this
    · intro g hg
      rw [mem_flagStab_iff]
      intro k
      by_cases hklast : (k : ℕ) = F''.len
      · have hk : k = Fin.last F''.len := Fin.ext hklast
        rw [hk]
        change ∀ v ∈ F''.top, specP Q g v ∈ F''.top
        obtain ⟨m, hmM, u, huU, rfl⟩ := hmul g hg
        intro v hv
        rw [hF''_top] at hv ⊢
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv
        have hu1 : specP Q u v₁ ∈ F'.top := flagStab_mapsTo huU.1 (Fin.last F'.len) hv₁
        have hu2 : specP Q u v₂ ∈ F'.top ⊔ wtSpan b wt w₀ := by
          have hdiff : specP Q u v₂ - v₂ ∈ F'.top := huU.2.2.1 v₂ (hw₀_orth hv₂)
          have : specP Q u v₂ = (specP Q u v₂ - v₂) + v₂ := by abel
          rw [this]
          exact Submodule.add_mem_sup hdiff hv₂
        have hm1 : ∀ z ∈ F'.top, specP Q m z ∈ F'.top := fun z hz =>
          flagStab_mapsTo (hle hmM) (Fin.last F'.len) hz
        have hm2 : ∀ z ∈ wtSpan b wt w₀, specP Q m z ∈ wtSpan b wt w₀ := fun z hz => by
          have hz' := isHomog_of_mem_wtSpan hz
          rw [isHomog_iff_wtProj] at hz'
          refine isHomog_iff_mem_wtSpan.1 ((isHomog_iff_wtProj _ _).2 ?_)
          have := congr($(hmM w₀) z)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at this
          rw [← this, hz']
        rw [specP_mul_apply, map_add]
        have huv : specP Q u v₁ + specP Q u v₂ ∈ F'.top ⊔ wtSpan b wt w₀ :=
          Submodule.add_mem _ (Submodule.mem_sup_left hu1) hu2
        obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 huv
        rw [← hac, map_add]
        exact Submodule.add_mem_sup (hm1 a ha) (hm2 c hc)
      · have hklt : (k : ℕ) < F'.len + 1 := by have := k.isLt; omega
        let k' : Fin (F'.len + 1) := ⟨k, hklt⟩
        have hkeq : k = eFin1 k'.castSucc := Fin.ext rfl
        rw [hkeq, hF''_cast k']
        exact fun v hv => flagStab_mapsTo hg k' hv
  -- Step 2: `flagUnip F' ≤ flagUnip F''` directly from the unipotent conditions.
  have hunip_le : flagUnip F' ≤ flagUnip F'' := by
    intro u hu
    refine ⟨hstab.symm ▸ hu.1, fun k v hv => ?_, fun v hv => ?_, hu.2.2.2⟩
    · by_cases hk : (k : ℕ) < F'.len
      · let k' : Fin F'.len := ⟨k, hk⟩
        have hsucc : F''.sub k.succ = F'.sub k'.succ := by
          have : k.succ = eFin1 k'.succ.castSucc := Fin.ext rfl
          rw [this, hF''_cast]
        have hcast : F''.sub k.castSucc = F'.sub k'.castSucc := by
          have : k.castSucc = eFin1 k'.castSucc.castSucc := Fin.ext rfl
          rw [this, hF''_cast]
        rw [hcast]
        exact hu.2.1 k' v (hsucc ▸ hv)
      · have hkeq : (k : ℕ) = F'.len := by have := k.isLt; omega
        have hsucc : F''.sub k.succ = F''.top :=
          congrArg F''.sub (Fin.ext (by simp [hkeq, hF''_len]))
        have hcast : F''.sub k.castSucc = F'.top := by
          have : k.castSucc = eFin1 (Fin.last F'.len).castSucc :=
            Fin.ext (by simp [eFin1, hkeq])
          rw [this, hF''_cast]; rfl
        rw [hcast]
        rw [hsucc, hF''_top] at hv
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv
        have hv1_orth : v₁ ∈ (bform Q).orthogonal F'.top := fun z hz =>
          bform_eq_zero_of_isTotallyIsotropic (F'.isotropic (Fin.last F'.len)) hz hv₁
        exact hu.2.2.1 (v₁ + v₂) (Submodule.add_mem _ hv1_orth (hw₀_orth hv₂))
    · have horth : (bform Q).orthogonal F''.top ≤ (bform Q).orthogonal F'.top := fun z hz y hy =>
        hz y (hF''_top ▸ Submodule.mem_sup_left hy)
      exact hF''_top ▸ Submodule.mem_sup_left (hu.2.2.1 v (horth hv))
  -- Step 3: reverse inclusion via `flagStab F' = M₀ · U'` and `flagLevi b wt' ⊓ flagUnip F'' = ⊥`.
  have hunip : flagUnip F'' = flagUnip F' := by
    refine le_antisymm (fun u'' hu'' => ?_) hunip_le
    obtain ⟨m, hmM, u', hu', rfl⟩ := hmul u'' (hstab ▸ hu''.1)
    have hM_eq : flagLevi (Q := Q) b wt' = flagLevi (Q := Q) b wt := flagLevi_eq_of_wtSpan_eq h1 h2
    have hm_unip : m ∈ flagUnip F'' := by
      have := (flagUnip F'').mul_mem hu'' ((flagUnip F'').inv_mem (hunip_le hu'))
      simpa [mul_assoc] using this
    have hm_inf : m ∈ flagLevi (Q := Q) b wt' ⊓ flagUnip F'' := ⟨hM_eq.symm ▸ hmM, hm_unip⟩
    rw [(hg'.isFlagSplitting_flag hQ).flagLevi_inf_flagUnip hQ, Subgroup.mem_bot] at hm_inf
    rw [hm_inf, one_mul]
    exact hu'
  exact ⟨hstab, hunip⟩

/-- When exactly one nonzero pair `{w₀, -w₀}` remains outside `s`, refining `F'` by `V_{w₀}` yields
a relabelled grading `wt'` of length `F₀.len` with the same stabilizer and unipotent radical. -/
private theorem exists_isWtGrading_of_snocStepSeq (hQ : IsNondeg Q) (hs : IsFlagSplitting F₀ b wt)
    (F' : IsotropicFlag Q) (hle : flagLevi (Q := Q) b wt ≤ flagStab F')
    (hmul : ∀ p ∈ flagStab F', ∃ m ∈ flagLevi (Q := Q) b wt, ∃ u ∈ flagUnip F', p = m * u)
    (s : Fin F'.len → ℤ)
    (hs_mem : ∀ j, s j ∈ Finset.univ.image wt) (hs_ne0 : ∀ j, s j ≠ 0)
    (hs_inj : Function.Injective s) (hs_no_neg : ∀ j₁ j₂, s j₁ ≠ -s j₂)
    (hsub : ∀ k : Fin (F'.len + 1),
      F'.sub k = ⨆ w ∈ (Finset.univ.filter (fun j : Fin F'.len => (j : ℕ) < k)).image s,
        wtSpan b wt w)
    {w₀ : ℤ} (hw₀im : w₀ ∈ Finset.univ.image wt) (hw₀ne0 : w₀ ≠ 0)
    (hw₀ns : ∀ j, s j ≠ w₀) (hw₀nns : ∀ j, s j ≠ -w₀)
    (hw₀_orth : wtSpan b wt w₀ ≤ (bform Q).orthogonal F'.top)
    (hcov : ∀ i : ι, wt i ≠ 0 →
      (∃ j : Fin F'.len, wt i = s j ∨ wt i = -s j) ∨ wt i = w₀ ∨ wt i = -w₀) :
    ∃ (wt' : ι → ℤ) (hg' : IsWtGrading Q b wt' F₀.len),
      (∀ u, ∃ u', wtSpan b wt u = wtSpan b wt' u') ∧
      (∀ u', ∃ u, wtSpan b wt' u' = wtSpan b wt u) ∧
      wtSpan b wt' 0 = wtSpan b wt 0 ∧
      flagStab (hg'.flag hQ) = flagStab F' ∧
      flagUnip (hg'.flag hQ) = flagUnip F' := by
  classical
  -- Step 1: append `w₀` to `s` and verify the signed-list hypotheses.
  let sExt : Fin (F'.len + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) s w₀
  have hsExt_mem : ∀ j, sExt j ∈ Finset.univ.image wt := fun j => by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa [sExt] using hw₀im
    · simpa [sExt] using hs_mem k
  have hsExt_ne0 : ∀ j, sExt j ≠ 0 := fun j => by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa [sExt] using hw₀ne0
    · simpa [sExt] using hs_ne0 k
  have hsExt_inj : Function.Injective sExt := by
    intro j₁ j₂ heq
    refine Fin.lastCases (fun h => ?_) (fun k₁ h => ?_) j₁ heq
    · refine Fin.lastCases (fun _ => rfl) (fun k₂ h => ?_) j₂ h
      simp only [sExt, Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h.symm (hw₀ns k₂)
    · refine Fin.lastCases (fun h => ?_) (fun k₂ h => ?_) j₂ h
      · simp only [sExt, Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd h (hw₀ns k₁)
      · simp only [sExt, Fin.snoc_castSucc] at h
        exact congrArg Fin.castSucc (hs_inj h)
  have hsExt_no_neg : ∀ j₁ j₂, sExt j₁ ≠ -sExt j₂ := by
    intro j₁ j₂ hneg
    refine Fin.lastCases (fun h => ?_) (fun k₁ h => ?_) j₁ hneg
    · refine Fin.lastCases (fun h => ?_) (fun k₂ h => ?_) j₂ h
      · simp only [sExt, Fin.snoc_last] at h; omega
      · simp only [sExt, Fin.snoc_last, Fin.snoc_castSucc] at h
        exact hw₀nns k₂ (by omega)
    · refine Fin.lastCases (fun h => ?_) (fun k₂ h => ?_) j₂ h
      · simp only [sExt, Fin.snoc_last, Fin.snoc_castSucc] at h
        exact hw₀nns k₁ h
      · simp only [sExt, Fin.snoc_castSucc] at h
        exact hs_no_neg k₁ k₂ h
  -- Step 2: count nonzero weight pairs to get `F'.len + 1 = F₀.len`, and build `wt'`.
  have hlen : F'.len + 1 = F₀.len := by
    let f : Fin (F'.len + 1) → Fin F₀.len := fun j =>
      ⟨(Int.natAbs (sExt j)) - 1, by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hsExt_mem j)
        have h1 := hs.wt_le i
        have h2 := hs.neg_len_le i
        have hne := hsExt_ne0 j
        omega⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun j₁ j₂ h => ?_, fun m => ?_⟩
      · have habs : (sExt j₁).natAbs = (sExt j₂).natAbs := by
          have ha1 : 0 < (sExt j₁).natAbs := Int.natAbs_pos.2 (hsExt_ne0 j₁)
          have ha2 : 0 < (sExt j₂).natAbs := Int.natAbs_pos.2 (hsExt_ne0 j₂)
          have := congrArg Fin.val h
          simp only [f] at this
          omega
        rcases Int.natAbs_eq_natAbs_iff.1 habs with heq | hneg
        · exact hsExt_inj heq
        · exact absurd hneg (hsExt_no_neg j₁ j₂)
      · obtain ⟨i, hi⟩ := hs.exists_wt_eq (w := (m : ℤ) + 1) (by omega) (by have := m.isLt; omega)
        rcases hcov i (by omega) with ⟨j, hj | hj⟩ | h | h
        · refine ⟨j.castSucc, Fin.ext ?_⟩; simp only [f, sExt, Fin.snoc_castSucc, ← hj, hi]; omega
        · refine ⟨j.castSucc, Fin.ext ?_⟩; simp only [f, sExt, Fin.snoc_castSucc]; omega
        · refine ⟨Fin.last F'.len, Fin.ext ?_⟩; simp only [f, sExt, Fin.snoc_last, ← h, hi]; omega
        · refine ⟨Fin.last F'.len, Fin.ext ?_⟩; simp only [f, sExt, Fin.snoc_last]; omega
    exact (Fintype.card_of_bijective hf_bij).symm.trans (by simp) |>.symm.trans (by simp)
  let eFin : Fin F₀.len ≃ Fin (F'.len + 1) := finCongr hlen.symm
  let s' : Fin F₀.len → ℤ := fun j => sExt (eFin j)
  obtain ⟨wt', hg', h1, h2, h0, hflag⟩ := exists_isWtGrading_of_signedList hQ hs s'
    (fun j => hsExt_mem (eFin j)) (fun j => hsExt_ne0 (eFin j))
    (hsExt_inj.comp eFin.injective) (fun j₁ j₂ => hsExt_no_neg (eFin j₁) (eFin j₂)) fun i hi => by
      rcases hcov i hi with ⟨j, hj⟩ | h | h
      · refine ⟨eFin.symm j.castSucc, ?_⟩; simpa [s', sExt] using hj
      · refine ⟨eFin.symm (Fin.last F'.len), ?_⟩; simp [s', sExt, h]
      · refine ⟨eFin.symm (Fin.last F'.len), ?_⟩; simp [s', sExt, h]
  -- Step 3: express the steps and top of `hg'.flag hQ` in terms of `F'` and apply the snoc lemma.
  set F'' := hg'.flag hQ
  have hF''_len : F''.len = F'.len + 1 := hlen.symm
  let eFin1 : Fin (F'.len + 1 + 1) ≃ Fin (F''.len + 1) := finCongr (by rw [hF''_len])
  have hF''_cast : ∀ k : Fin (F'.len + 1), F''.sub (eFin1 k.castSucc) = F'.sub k := by
    intro k
    rw [hflag, hsub]
    apply le_antisymm
    · refine iSup₂_le fun j hj => ?_
      have hjlt : (eFin j : ℕ) < k := by simpa [eFin, eFin1] using hj
      have hlt_len : (eFin j : ℕ) < F'.len := lt_of_lt_of_le hjlt (Nat.le_of_lt_succ k.isLt)
      let j' : Fin F'.len := ⟨eFin j, hlt_len⟩
      have hej : eFin j = j'.castSucc := Fin.ext rfl
      have hsj : s' j = s j' := by simp [s', sExt, hej]
      rw [hsj]
      exact le_iSup₂_of_le (s j')
        (Finset.mem_image.2 ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ _, hjlt⟩, rfl⟩) le_rfl
    · refine iSup₂_le fun w hw => ?_
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hw
      have hjlt : (eFin.symm j'.castSucc : ℕ) < (eFin1 k.castSucc : ℕ) := by
        simpa [eFin, eFin1] using (Finset.mem_filter.1 hj').2
      exact le_iSup₂_of_le (eFin.symm j'.castSucc) hjlt (by simp [s', sExt])
  have hF''_top : F''.top = F'.top ⊔ wtSpan b wt w₀ := by
    rw [IsotropicFlag.top, hflag, IsotropicFlag.top, hsub]
    apply le_antisymm
    · refine iSup₂_le fun j _ => ?_
      simp only [s', sExt]
      refine Fin.lastCases ?_ (fun k => ?_) (eFin j)
      · simp only [Fin.snoc_last]; exact le_sup_right
      · simp only [Fin.snoc_castSucc]
        exact le_trans (le_iSup₂_of_le (s k)
          (Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩) le_rfl)
          le_sup_left
    · refine sup_le (iSup₂_le fun w hw => ?_) ?_
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
        have hlt : (eFin.symm k.castSucc : ℕ) < (Fin.last F''.len : ℕ) := by
          rw [Fin.val_last, hF''_len]; simp [eFin]
        exact le_iSup₂_of_le (eFin.symm k.castSucc) hlt (by simp [s', sExt])
      · have hlt : (eFin.symm (Fin.last F'.len) : ℕ) < (Fin.last F''.len : ℕ) := by
          rw [Fin.val_last, hF''_len]; simp [eFin]
        exact le_iSup₂_of_le (eFin.symm (Fin.last F'.len)) hlt (by simp [s', sExt])
  obtain ⟨hstab, hunip⟩ := flagStab_and_flagUnip_eq_of_snoc hQ hg' h1 h2 hle hmul hw₀_orth
    hF''_len hF''_cast hF''_top
  exact ⟨wt', hg', h1, h2, h0, hstab, hunip⟩

/-- **Classification of isotropic flags having a reduced `flagLevi b wt` as a Levi subgroup**:
given `F'` with `M₀ ≤ flagStab F'` and `flagStab F' = M₀ · flagUnip F'`, there is a relabelling
`wt'` of `wt` (`IsWtGrading Q b wt' F₀.len`) with the same weight spaces and the same weight-`0`
space whose flag `F'' = hg'.flag hQ` satisfies `flagStab F'' = flagStab F'` and
`flagUnip F'' = flagUnip F'`. -/
theorem exists_isWtGrading_flagStab_eq_of_isLevi (hQ : IsNondeg Q) (hs : IsFlagSplitting F₀ b wt)
    (hred : ¬ IsHypPlane (Q.comp (wtSpan b wt 0).subtype))
    (hτ : ∃ τ : K, τ ≠ 0 ∧ Function.Injective (fun k : ℤ => τ ^ k))
    (F' : IsotropicFlag Q)
    (hle : flagLevi (Q := Q) b wt ≤ flagStab F')
    (hmul : ∀ p ∈ flagStab F', ∃ m ∈ flagLevi (Q := Q) b wt, ∃ u ∈ flagUnip F', p = m * u) :
    ∃ (wt' : ι → ℤ) (hg' : IsWtGrading Q b wt' F₀.len),
      (∀ u, ∃ u', wtSpan b wt u = wtSpan b wt' u') ∧
      (∀ u', ∃ u, wtSpan b wt' u' = wtSpan b wt u) ∧
      wtSpan b wt' 0 = wtSpan b wt 0 ∧
      flagStab (hg'.flag hQ) = flagStab F' ∧
      flagUnip (hg'.flag hQ) = flagUnip F' := by
  classical
  have := Module.Finite.of_basis b
  -- Step 1: extract the step sequence `s` of `F'` and the set `U` of uncovered nonzero weights.
  obtain ⟨s, hs_mem, hs_ne0, hs_inj, hs_no_neg, hsub⟩ :=
    exists_stepSeq_of_isLevi hQ hs hred hτ F' hle hmul
  let S_top : Finset ℤ := Finset.univ.image s
  have htop_eq : F'.top = ⨆ w ∈ S_top, wtSpan b wt w := by
    rw [IsotropicFlag.top, hsub (Fin.last F'.len)]
    have hflt : Finset.univ.filter (fun j : Fin F'.len => (j : ℕ) < (Fin.last F'.len : ℕ)) =
        Finset.univ := Finset.filter_true_of_mem fun j _ => j.isLt
    rw [hflt]
  let U : Finset ℤ := (Finset.univ.image wt).filter (fun w => w ≠ 0 ∧ w ∉ S_top ∧ -w ∉ S_top)
  by_cases hU : U = ∅
  · -- Case 1: no nonzero weight pair remains; `exists_isWtGrading_of_fullStepSeq` concludes.
    refine exists_isWtGrading_of_fullStepSeq hQ hs F' s hs_mem hs_ne0 hs_inj hs_no_neg hsub ?_
    intro i hi
    have hnotU : wt i ∉ U := hU.symm ▸ Finset.notMem_empty _
    have him : wt i ∈ Finset.univ.image wt := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simp only [U, Finset.mem_filter, him, hi, true_and, not_and_or, not_not, false_or] at hnotU
    rcases hnotU with h | h
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h; exact ⟨j, Or.inl hj.symm⟩
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h; exact ⟨j, Or.inr (by omega)⟩
  · -- Case 2: remaining subspace `R ⊥ F'.top`; transvections inside `R` force `U = {w₀, -w₀}`.
    let R : Submodule K V := (⨆ w ∈ U, wtSpan b wt w) ⊔ wtSpan b wt 0
    have hR_orth : R ≤ (bform Q).orthogonal F'.top := by
      refine sup_le (iSup₂_le fun w hw => Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨i, hi, rfl⟩
        simp only [Set.mem_ofPred_eq] at hi
        intro y hy
        rw [htop_eq] at hy
        have hle_ker : (⨆ u ∈ S_top, wtSpan b wt u) ≤ LinearMap.ker ((bform Q).flip (b i)) :=
          iSup₂_le fun u hu => Submodule.span_le.2 (by
            rintro _ ⟨j, hj, rfl⟩
            simp only [Set.mem_ofPred_eq] at hj
            change bform Q (b j) (b i) = 0
            refine hs.orth j i fun hsum => ?_
            exact (Finset.mem_filter.1 hw).2.2.2 (show -w ∈ S_top by rwa [show -w = u by omega]))
        exact LinearMap.mem_ker.1 (hle_ker hy)
      · rintro _ ⟨i, hi, rfl⟩
        simp only [Set.mem_ofPred_eq] at hi
        intro y hy
        rw [htop_eq] at hy
        have hle_ker : (⨆ u ∈ S_top, wtSpan b wt u) ≤ LinearMap.ker ((bform Q).flip (b i)) :=
          iSup₂_le fun u hu => Submodule.span_le.2 (by
            rintro _ ⟨j, hj, rfl⟩
            simp only [Set.mem_ofPred_eq] at hj
            change bform Q (b j) (b i) = 0
            obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
            have := hs_ne0 k
            exact hs.orth j i (by omega))
        exact LinearMap.mem_ker.1 (hle_ker hy)
    have hR_disj : Disjoint R F'.top := by
      rw [Submodule.disjoint_def]
      intro v hvR hvF
      rw [← sum_wtProj_eq_self (b := b) (wt := wt) v]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : w ∈ S_top
      · obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := Submodule.mem_sup.1 hvR
        have hw_notU : w ∉ U := fun h => (Finset.mem_filter.1 h).2.2.1 hw
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
        rw [map_add, wtProj_eq_zero_of_mem_biSup hw_notU hr₁, wtProj_apply_of_mem_wtSpan hr₂,
          ite_eq_right (Ne.symm (hs_ne0 k)), add_zero]
      · exact wtProj_eq_zero_of_mem_biSup hw (htop_eq ▸ hvF)
    -- Every `g ∈ GSpin(Q)` fixing `F'.top` and preserving `R` preserves each `V_w` (`w ∈ U`).
    have hR_pres : ∀ g : GSpin Q, (∀ v ∈ F'.top, specP Q g v = v) →
        (∀ v ∈ R, specP Q g v ∈ R) →
        ∀ w ∈ U, ∀ v ∈ wtSpan b wt w, specP Q g v ∈ wtSpan b wt w := by
      intro g hgfix hgR w hw v hv
      have hgP : g ∈ flagStab F' := (mem_flagStab_iff).2 fun k x hx => by
        rw [hgfix x (F'.strictMono.monotone (Fin.le_last k) hx)]; exact hx
      obtain ⟨m, hmM, u, huU, rfl⟩ := hmul g hgP
      have hvR : v ∈ R := Submodule.mem_sup_left (Submodule.mem_iSup_of_mem w
        (Submodule.mem_iSup_of_mem hw hv))
      have hdiff : specP Q u v - v ∈ F'.top := huU.2.2.1 v (hR_orth hvR)
      have hmv : specP Q m v ∈ wtSpan b wt w := by
        have hv' := isHomog_of_mem_wtSpan hv
        rw [isHomog_iff_wtProj] at hv'
        refine isHomog_iff_mem_wtSpan.1 ((isHomog_iff_wtProj _ _).2 ?_)
        have := congr($(hmM w) v)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at this
        rw [← this, hv']
      have hmR : specP Q m v ∈ R := Submodule.mem_sup_left (Submodule.mem_iSup_of_mem w
        (Submodule.mem_iSup_of_mem hw hmv))
      have hmdiff_F : specP Q m (specP Q u v - v) ∈ F'.top :=
        flagStab_mapsTo (hle hmM) (Fin.last F'.len) hdiff
      have hmdiff_R : specP Q m (specP Q u v - v) ∈ R := by
        have : specP Q m (specP Q u v - v) = specP Q (m * u) v - specP Q m v := by
          rw [map_sub, specP_mul_apply]
        rw [this]
        exact R.sub_mem (hgR v hvR) hmR
      have hzero : specP Q m (specP Q u v - v) = 0 :=
        Submodule.disjoint_def.1 hR_disj _ hmdiff_R hmdiff_F
      have heq : specP Q (m * u) v = specP Q m v := by
        rw [specP_mul_apply]
        have := congrArg (· + specP Q m v) hzero
        rwa [map_sub, sub_add_cancel, zero_add] at this
      rwa [heq]
    -- Pick `w₀ ∈ U`; a transvection between `V_{-w₀}` and `V_w` rules out `w ∉ {w₀, -w₀}`.
    obtain ⟨w₀, hw₀U⟩ := Finset.ne_empty_iff_nonempty.1 hU
    obtain ⟨hw₀im, hw₀ne0, hw₀ns, hw₀nns⟩ := Finset.mem_filter.1 hw₀U
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hw₀im
    set w₀ : ℤ := wt i₀
    set x₀ : V := b i₀
    have hx₀w : x₀ ∈ wtSpan b wt w₀ := basis_mem_wtSpan i₀
    obtain ⟨e₀, he₀w, hx₀e₀⟩ := exists_dual_eq_one hQ hs hx₀w (b.ne_zero i₀)
    have hQe₀ : Q e₀ = 0 := by
      rw [← QuadraticMap.associated_eq_self_apply K Q]
      exact bform_eq_zero_of_mem_wtSpan hs.orth he₀w he₀w (by omega)
    have hnw₀U : -w₀ ∈ U := by
      obtain ⟨k, hk, -⟩ := exists_bform_ne_of_orth hQ hs.orth i₀
      exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩, by omega, hw₀nns,
        by rwa [neg_neg]⟩
    have he₀R : e₀ ∈ R := Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (-w₀)
      (Submodule.mem_iSup_of_mem hnw₀U he₀w))
    have hU_sub : ∀ w ∈ U, w = w₀ ∨ w = -w₀ := by
      intro w hwU
      by_contra hne
      push Not at hne
      obtain ⟨hwim, hwne0, -, -⟩ := Finset.mem_filter.1 hwU
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hwim
      have hbjR : b j ∈ R := Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (wt j)
        (Submodule.mem_iSup_of_mem hwU (basis_mem_wtSpan j)))
      have he₀bj : bform Q e₀ (b j) = 0 :=
        bform_eq_zero_of_mem_wtSpan hs.orth he₀w (basis_mem_wtSpan j) (by omega)
      have hQbj : Q (b j) = 0 := by
        rw [← QuadraticMap.associated_eq_self_apply K Q]; exact hs.orth j j (by omega)
      have hfix : ∀ z ∈ F'.top, specP Q (gspinTransvection hQ hQe₀ he₀bj) z = z := fun z hz => by
        rw [specP_gspinTransvection, bform_comm Q e₀ z, hR_orth he₀R z hz,
          bform_comm Q (b j) z, hR_orth hbjR z hz]
        simp
      have hR : ∀ z ∈ R, specP Q (gspinTransvection hQ hQe₀ he₀bj) z ∈ R := fun z hz => by
        rw [specP_gspinTransvection]
        exact R.sub_mem (R.sub_mem (R.add_mem hz (R.smul_mem _ hbjR)) (R.smul_mem _ he₀R))
          (R.smul_mem _ he₀R)
      have hpres := hR_pres _ hfix hR w₀ hw₀U x₀ hx₀w
      rw [specP_gspinTransvection, hQbj, mul_zero, zero_mul, zero_smul, sub_zero,
        bform_comm Q e₀ x₀, hx₀e₀, mul_one,
        bform_eq_zero_of_mem_wtSpan hs.orth (basis_mem_wtSpan j) hx₀w (by omega),
        mul_zero, zero_smul, sub_zero] at hpres
      have hpw := wtProj_apply_of_mem_wtSpan hpres (wt j)
      rw [ite_eq_right (Ne.symm hne.1)] at hpw
      rw [map_add, map_smul, wtProj_apply_of_mem_wtSpan hx₀w, ite_eq_right (Ne.symm hne.1),
        zero_add, wtProj_basis, ite_eq_left rfl] at hpw
      exact b.ne_zero j ((smul_eq_zero.1 hpw).resolve_left (two_ne_zero' K))
    refine exists_isWtGrading_of_snocStepSeq hQ hs F' hle hmul s hs_mem hs_ne0 hs_inj hs_no_neg
      hsub hw₀im hw₀ne0 (fun j hj => hw₀ns (Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩))
      (fun j hj => hw₀nns (Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩))
      (le_trans (le_trans (le_iSup₂_of_le w₀ hw₀U le_rfl) le_sup_left) hR_orth) ?_
    intro i hi
    by_cases hU' : wt i ∈ U
    · exact Or.inr (hU_sub (wt i) hU')
    · have him : wt i ∈ Finset.univ.image wt := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      simp only [U, Finset.mem_filter, him, hi, true_and, not_and_or, not_not, false_or] at hU'
      rcases hU' with h | h
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h; exact Or.inl ⟨j, Or.inl hj.symm⟩
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h; exact Or.inl ⟨j, Or.inr (by omega)⟩

end LeviParabolics

namespace GGPData.FlagLeviDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}

/-- **`𝒫(M)` is finite**: if `M ⊆ P_{F_W} × P_{F_V}`, the two stabilizers contain the factors of
`M`, and there are finitely many such stabilizers in each factor (`finite_flagStab_ge_flagLevi`). -/
theorem finite_parabolics (L : d.FlagLeviDatum) : (d.parabolics L.M).Finite := by
  have hτ : ∃ τ : F, τ ≠ 0 ∧ Function.Injective (fun k : ℤ => τ ^ k) :=
    ⟨2, two_ne_zero, two_zpow_injective⟩
  refine ((finite_flagStab_ge_flagLevi d.nondeg L.hsW hτ).image2
    (fun A B => A.comap d.fst ⊓ B.comap d.snd)
    (finite_flagStab_ge_flagLevi d.nondeg_QV L.hsV hτ)).subset ?_
  rintro _ ⟨FW, FV, rfl, hL⟩
  obtain ⟨hW, hV⟩ := comap_fst_inf_comap_snd_le_iff.1 hL.le
  exact ⟨_, ⟨hW, FW, rfl⟩, _, ⟨hV, FV, rfl⟩, rfl⟩

end GGPData.FlagLeviDatum

end GSpinGGP
