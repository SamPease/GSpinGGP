/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GxThetaBP
import GSpinGGP.TraceFormula.GxThetaRead

/-!
# Extending a Levi datum of `G'_x` to `G`, and `K_x` from a special compact subgroup of `G'_x`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `G'_x = d.restrictFix x hx` the
GGP datum on `(W'_x, V'_x)` and `G_x = Z_G(diag x)` the image of
`centProd : G'_x × T_x × T_x → G` (`range_centProd`).  At a point `y = centProd (g', s₁, s₂)` the
weighted orbital integrals of Beuzart-Plessis (Astérisque 418, §1.10, p. 36) entering `θ_f(y)`
(§5.2, p. 109) for the group `G_x` need a presentation of `M(y) = Z_G(A_{G_y})` as a Levi of `G`,
and a compact subgroup `K_x` of `G_x(F)` with the Iwasawa decomposition (`GxIwasawaK`), contained
in a special maximal compact subgroup (`GxIwasawaK.IsSpecialVia`)
(`ReducedLeviDatum.thetaGxBP`).  This file builds both from the presentation `(L', K')` that
`thetaF` uses for `G'_x` at `g'`:

* `L = extendFix L'` keeps the isotropic flags of `L'` (inside `W'_x`, `V'_x`) and puts the
  orthogonal complements `W''_x`, `V''_x` in weight `0`: the basis of `L'` is extended by a basis
  of the orthogonal complement of the image (`extBasis`, `IsWtGrading.extend`).  The weight-`0`
  spaces are the old ones plus `W''_x`, `V''_x`, so `L` is reduced as soon as `W''_x`, `V''_x` are
  not hyperbolic planes (`not_isHypPlane_extBW`, a Witt-index count).  They are not when `T_x(F)`
  has an elliptic regular element (`not_isHypPlane_rangeOrth_fixIsoW`: the hyperbolic torus of a
  hyperbolic plane `W''_x` would lie in the centralizer of that element, which is compact modulo
  `F^×`), and `V''_x ≅ W''_x` (`rangeOrthFixIsoVEquiv`).
* `fixEmbed(L'.M) ⊆ L.M`, `T_x × T_x ⊆ L.M` (the torus fixes `W'_x` pointwise) and
  `fixEmbed(A_{M'}) ⊆ A_M` (`fixEmbed_mem_AMF_extendFix`).
* `L.M = M(y)` (`isMx_extendFix`) when `L'.M = M'(g')`, the `sᵢ` are elliptic regular in
  `T_x`, `y` is regular in `G`, and `G_y(F)` is the image of the factor centralizers.
* `K_x = fixEmbed(K')` (`gxIwasawaKOfFix`) satisfies the Iwasawa decomposition on `G_x(F)` for
  the parabolics of `L.M` once each of them contains the image of a parabolic of `G'_x` with Levi
  `L'.M` (`hpar`); it is admissible in the sense of `GxIwasawaK.IsSpecialVia` by construction.

## Main definitions and results

* `extBasis`, `IsWtGrading.extend`: a weight grading extended by `0` along an isometric embedding.
* `GGPData.not_isHypPlane_rangeOrth_fixIsoW`, `GGPData.not_isHypPlane_rangeOrth_fixIsoV`: `W''_x`,
  `V''_x` are not hyperbolic planes when `T_x(F)` has an elliptic regular element.
* `GGPData.extendFix`: the extended reduced Levi datum.
* `GGPData.gxIwasawaKOfFix`, `GGPData.isSpecialVia_gxIwasawaKOfFix`: `K_x = fixEmbed(K')`.
* `GGPData.isMx_extendFix`: `L.M = M(y)` at `y = centProd (g', s₁, s₂)`.
* `GGPData.isMx_extendFix_thetaPres`, `GGPData.isSpecialVia_gxIwasawaKOfFix_thetaPres`: both, for
  the presentation `thetaPres` chooses at `g'`; `GGPData.exists_isMx_isSpecialVia` packages them.
-/

noncomputable section

open Module

namespace GSpinGGP

/-! ## 1. Extending a weight grading along an isometric embedding -/

section GradingExtend

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
variable [FiniteDimensional K V₁] [FiniteDimensional K V₂]
variable {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}

/-- `j(V₁)^⊥`. -/
abbrev rangeOrth (j : Q₁ →qᵢ Q₂) : Submodule K V₂ :=
  (bform Q₂).orthogonal (LinearMap.range j.toLinearMap)

/-- **Being a hyperbolic plane is invariant under isometry.** -/
theorem isHypPlane_of_isometryEquiv {U₁ U₂ : Type*} [AddCommGroup U₁] [Module K U₁]
    [AddCommGroup U₂] [Module K U₂] [FiniteDimensional K U₁] [FiniteDimensional K U₂]
    {P₁ : QuadraticForm K U₁} {P₂ : QuadraticForm K U₂} (e : P₁.IsometryEquiv P₂)
    (h : IsHypPlane P₁) : IsHypPlane P₂ :=
  ⟨e.toLinearEquiv.finrank_eq.symm.trans h.1, LeviAux.isNondeg_of_isometryEquiv e h.2.1,
    (QuadClassify.wittIndex_eq_of_isometryEquiv e).symm.trans h.2.2⟩

/-- **The basis `j(b) ∪ b^⊥` of `V₂`**: the image of a basis `b` of `V₁` under an isometric
embedding `j` of the nondegenerate `V₁`, completed by a basis of `j(V₁)^⊥`. -/
def extBasis (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) {ι : Type*} (b : Basis ι K V₁) :
    Basis (ι ⊕ Fin (finrank K (rangeOrth j))) K V₂ :=
  ((b.map (LinearEquiv.ofInjective j.toLinearMap (injective_of_isNondeg j hj))).prod
    (Module.finBasis K (rangeOrth j))).map
    (Submodule.prodEquivOfIsCompl _ _ (isCompl_range_orthogonal j hj))

variable (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) {ι : Type*} (b : Basis ι K V₁)

@[simp] theorem extBasis_inl (i : ι) : extBasis j hj b (Sum.inl i) = j (b i) := by
  simp [extBasis]

theorem extBasis_inr (k : Fin (finrank K (rangeOrth j))) :
    extBasis j hj b (Sum.inr k) = (Module.finBasis K (rangeOrth j) k : V₂) := by
  simp [extBasis]

theorem extBasis_inr_mem (k : Fin (finrank K (rangeOrth j))) :
    extBasis j hj b (Sum.inr k) ∈ rangeOrth j := by
  rw [extBasis_inr]; exact Submodule.coe_mem _

/-- The coordinates of `j v` in `extBasis` are those of `v` in `b`, on the `ι` part. -/
theorem extBasis_repr_map (v : V₁) :
    (extBasis j hj b).repr (j v) = Finsupp.mapDomain Sum.inl (b.repr v) := by
  have h : (extBasis j hj b).repr.toLinearMap ∘ₗ j.toLinearMap =
      Finsupp.lmapDomain K K Sum.inl ∘ₗ b.repr.toLinearMap := by
    refine b.ext fun i => ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      QuadraticMap.Isometry.coe_toLinearMap, Basis.repr_self, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    rw [← extBasis_inl j hj b i, Basis.repr_self]
  exact congr($h v)

theorem extBasis_repr_map_inl (v : V₁) (i : ι) :
    (extBasis j hj b).repr (j v) (Sum.inl i) = b.repr v i := by
  rw [extBasis_repr_map]; exact Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ _

theorem extBasis_repr_map_inr (v : V₁) (k : Fin (finrank K (rangeOrth j))) :
    (extBasis j hj b).repr (j v) (Sum.inr k) = 0 := by
  rw [extBasis_repr_map, Finsupp.mapDomain_of_notMem_range]
  rintro ⟨i, hi⟩; exact Sum.inl_ne_inr hi

/-- The coordinates of `u ∈ j(V₁)^⊥` in `extBasis` vanish on the `ι` part. -/
theorem extBasis_repr_orth_inl {u : V₂} (hu : u ∈ rangeOrth j) (i : ι) :
    (extBasis j hj b).repr u (Sum.inl i) = 0 := by
  set e := Module.finBasis K (rangeOrth j)
  have h : (extBasis j hj b).repr.toLinearMap ∘ₗ (rangeOrth j).subtype =
      Finsupp.lmapDomain K K Sum.inr ∘ₗ e.repr.toLinearMap := by
    refine e.ext fun k => ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Submodule.coe_subtype, Basis.repr_self, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    rw [← extBasis_inr j hj b k, Basis.repr_self]
  have := congr($h ⟨u, hu⟩)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Submodule.coe_subtype, Finsupp.lmapDomain_apply] at this
  rw [this, Finsupp.mapDomain_of_notMem_range]
  rintro ⟨k, hk⟩; exact Sum.inr_ne_inl hk

variable [Fintype ι] {wt : ι → ℤ} {n : ℕ}

/-- **The extended grading**: weights `wt` on `j(b)` and `0` on `j(V₁)^⊥`. -/
theorem IsWtGrading.extend (hg : IsWtGrading Q₁ b wt n) :
    IsWtGrading Q₂ (extBasis j hj b) (Sum.elim wt 0) n where
  orth i k h := by
    rcases i with i | i <;> rcases k with k | k
    · simpa [bform_isometry] using hg.orth i k (by simpa using h)
    · rw [extBasis_inl]
      exact bform_map_orthogonal_range j ⊤ _ ⟨_, trivial, rfl⟩ _ (extBasis_inr_mem j hj b k)
    · rw [extBasis_inl, bform_comm]
      exact bform_map_orthogonal_range j ⊤ _ ⟨_, trivial, rfl⟩ _ (extBasis_inr_mem j hj b i)
    · exact (h (by simp)).elim
  sum_wt := by simp [Fintype.sum_sum_type, hg.sum_wt]
  wt_le i := by
    rcases i with i | i
    · exact hg.wt_le i
    · simp
  exists_wt_eq w h1 h2 := by
    obtain ⟨i, hi⟩ := hg.exists_wt_eq w h1 h2
    exact ⟨Sum.inl i, hi⟩

omit [Fintype ι] in
/-- `j v` is homogeneous of weight `w` for the extended grading when `v` is for `wt`. -/
theorem isHomog_extBasis_map {v : V₁} {w : ℤ} (hv : IsHomog b wt v w) :
    IsHomog (extBasis j hj b) (Sum.elim wt 0) (j v) w := by
  rintro (i | k) hi
  · rw [extBasis_repr_map_inl]; exact hv i hi
  · exact extBasis_repr_map_inr j hj b v k

omit [Fintype ι] in
/-- A vector of `j(V₁)^⊥` is homogeneous of weight `0` for the extended grading. -/
theorem isHomog_extBasis_orth {u : V₂} (hu : u ∈ rangeOrth j) :
    IsHomog (extBasis j hj b) (Sum.elim wt 0) u 0 := by
  rintro (i | k) hi
  · exact extBasis_repr_orth_inl j hj b hu i
  · exact (hi rfl).elim

omit [Invertible (2 : K)] [FiniteDimensional K V₂] [Fintype ι] in
/-- A basis vector is homogeneous of its own weight. -/
theorem isHomog_basis_self {κ : Type*} (e : Basis κ K V₂) (wt' : κ → ℤ) (k : κ) :
    IsHomog e wt' (e k) (wt' k) := by
  intro i hi
  rw [e.repr_self, Finsupp.single_eq_of_ne]
  rintro rfl; exact hi rfl

omit [Fintype ι] in
/-- **`GSpin(V₁)` maps into the extended Levi subgroup**: `g ∈ M(b, wt)` gives
`GSpin.map j g ∈ M(j(b) ∪ b^⊥, wt ∪ 0)` (`P(GSpin.map j g)` is `P(g)` on `j(V₁)` and the identity
on `j(V₁)^⊥`). -/
theorem map_mem_flagLevi_extBasis {g : GSpin Q₁} (hg : g ∈ flagLevi (Q := Q₁) b wt) :
    GSpin.map j hj g ∈ flagLevi (Q := Q₂) (extBasis j hj b) (Sum.elim wt 0) := by
  refine mem_flagLevi_iff.2 fun k => ?_
  rcases k with i | k
  · rw [extBasis_inl, specP_map_apply]
    exact isHomog_extBasis_map j hj b (mem_flagLevi_iff.1 hg i)
  · have hu := extBasis_inr_mem j hj b k
    rw [specP_map_apply_of_orth j hj g fun v => by
      rw [polar_eq_two_mul_bform]
      exact mul_eq_zero_of_right _ (bform_map_orthogonal_range j ⊤ _ ⟨v, trivial, rfl⟩ _ hu)]
    exact isHomog_basis_self _ _ _

omit [Fintype ι] in
/-- **An element fixing `j(V₁)` pointwise lies in the extended Levi subgroup**: it preserves
`j(V₁)^⊥`, which has weight `0`. -/
theorem mem_flagLevi_extBasis_of_fix {t : GSpin Q₂} (ht : ∀ v, specP Q₂ t (j v) = j v) :
    t ∈ flagLevi (Q := Q₂) (extBasis j hj b) (Sum.elim wt 0) := by
  refine mem_flagLevi_iff.2 fun k => ?_
  rcases k with i | k
  · rw [extBasis_inl, ht]
    exact isHomog_extBasis_map j hj b (isHomog_basis_self b wt i)
  · have hu := extBasis_inr_mem j hj b k
    refine isHomog_extBasis_orth j hj b ?_
    refine LinearMap.BilinForm.mem_orthogonal_iff.2 ?_
    rintro _ ⟨v, rfl⟩
    change bform Q₂ (j v) (specP Q₂ t _) = 0
    rw [← ht v, bform_specP]
    exact bform_map_orthogonal_range j ⊤ _ ⟨v, trivial, rfl⟩ _ hu

omit [Fintype ι] in
/-- The weight-`0` space of the extended grading is `j(V₁,₀) ⊕ j(V₁)^⊥`. -/
theorem wtSpan_extBasis_zero :
    wtSpan (extBasis j hj b) (Sum.elim wt 0) 0 =
      (wtSpan b wt 0).map j.toLinearMap ⊔ rangeOrth j := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    rcases k with i | k
    · refine Submodule.mem_sup_left ⟨b i, Submodule.subset_span ⟨i, hk, rfl⟩, ?_⟩
      simp
    · exact Submodule.mem_sup_right (extBasis_inr_mem j hj b k)
  · refine sup_le ?_ ?_
    · rw [wtSpan, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨Sum.inl i, hi, ?_⟩
      simp
    · intro u hu
      rw [← (extBasis j hj b).linearCombination_repr u]
      refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
      rcases k with i | k
      · exact absurd (extBasis_repr_orth_inl j hj b hu i) (Finsupp.mem_support_iff.1 hk)
      · exact Submodule.subset_span ⟨Sum.inr k, rfl, rfl⟩

omit [Fintype ι] in
/-- **The weight-`0` space of the extended grading is not a hyperbolic plane** when neither the
weight-`0` space of `wt` nor `j(V₁)^⊥` is, and `j(V₁)^⊥` has even dimension. -/
theorem not_isHypPlane_wtSpan_extBasis_zero
    (h₁ : ¬ IsHypPlane (Q₁.comp (wtSpan b wt 0).subtype))
    (h₂ : ¬ IsHypPlane (Q₂.comp (rangeOrth j).subtype))
    (heven : Even (finrank K (rangeOrth j))) :
    ¬ IsHypPlane (Q₂.comp (wtSpan (extBasis j hj b) (Sum.elim wt 0) 0).subtype) := by
  rw [wtSpan_extBasis_zero]
  set A := (wtSpan b wt 0).map j.toLinearMap
  set R := rangeOrth j
  intro hH
  have hdisj : Disjoint A R := disjoint_map_orthogonal_range j hj _
  have hdim : finrank K ↥(A ⊔ R) = finrank K A + finrank K R := by
    have := Submodule.finrank_sup_add_finrank_inf_eq A R
    rw [hdisj.eq_bot, finrank_bot, add_zero] at this
    exact this
  have h2 : finrank K ↥(A ⊔ R) = 2 := hH.1
  obtain ⟨r, hr⟩ := heven
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · have hR : R = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    rw [hR, sup_bot_eq] at hH
    exact h₁ (isHypPlane_of_isometryEquiv
      (j.equivalent_restrict_map (injective_of_isNondeg j hj) (wtSpan b wt 0)).some.symm hH)
  · have hA : A = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    rw [hA, bot_sup_eq] at hH
    exact h₂ hH

omit [Fintype ι] in
/-- **`GSpin(V₁)` maps the split centre into the extended split centre**: an element acting by
`t(wtᵢ)` on `bᵢ` (`t 0 = 1`) acts by `t(wt)` on `j(b)` and trivially on `j(V₁)^⊥`. -/
theorem map_mem_wtScalar_extBasis {g : GSpin Q₁} (hg : g ∈ wtScalar Q₁ b wt) :
    GSpin.map j hj g ∈ wtScalar Q₂ (extBasis j hj b) (Sum.elim wt 0) := by
  obtain ⟨t, ht0, ht⟩ := hg
  refine ⟨t, ht0, fun k => ?_⟩
  rcases k with i | k
  · rw [extBasis_inl, specP_map_apply, ht, map_smul]; rfl
  · have hu := extBasis_inr_mem j hj b k
    rw [specP_map_apply_of_orth j hj g fun v => by
      rw [polar_eq_two_mul_bform]
      exact mul_eq_zero_of_right _ (bform_map_orthogonal_range j ⊤ _ ⟨v, trivial, rfl⟩ _ hu)]
    simp [ht0]

end GradingExtend

namespace GGPData

/-! ## 2. `W''_x = (W'_x)^⊥`, `V''_x = (V'_x)^⊥`, and compactness in `T_x(F)` -/

section Complement

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

include hx in
/-- `(W'_x)^⊥` in `W` has the dimension of `W''_x`, which is even for semisimple `x`. -/
theorem even_finrank_rangeOrth_fixIsoW
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    Even (finrank F (rangeOrth (d.fixIsoW x))) := by
  have hc := isCompl_range_orthogonal (d.fixIsoW x) (d.restrictFix x hx).nondeg
  have hr : LinearMap.range (d.fixIsoW x).toLinearMap = fixedSub x := by
    change LinearMap.range ((fixedSub x).subtype ∘ₗ (d.fixEquiv x).toLinearMap) = _
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  have h2 := Submodule.finrank_add_eq_of_isCompl
    (isCompl_fixedSub_movedSub x (fixedSub_inf_movedSub_of_isSS x hxss))
  have h1 : finrank F (fixedSub x) + finrank F (rangeOrth (d.fixIsoW x)) =
      finrank F (Fin d.m → F) := by
    rw [← hr]; exact Submodule.finrank_add_eq_of_isCompl hc
  have : finrank F (rangeOrth (d.fixIsoW x)) = finrank F (movedSub x) := by omega
  rw [this]
  exact even_finrank_movedSub d.nondeg x hxss

/-- `(V'_x)^⊥` in `V` has the dimension of `(W'_x)^⊥` in `W`. -/
theorem finrank_rangeOrth_fixIsoV :
    finrank F (rangeOrth (d.fixIsoV hx)) = finrank F (rangeOrth (d.fixIsoW x)) := by
  have hcV : finrank F (LinearMap.range (d.fixIsoV hx).toLinearMap) +
      finrank F (rangeOrth (d.fixIsoV hx)) = finrank F d.V := Submodule.finrank_add_eq_of_isCompl
    (isCompl_range_orthogonal (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV)
  have hcW : finrank F (LinearMap.range (d.fixIsoW x).toLinearMap) +
      finrank F (rangeOrth (d.fixIsoW x)) = finrank F (Fin d.m → F) :=
    Submodule.finrank_add_eq_of_isCompl
    (isCompl_range_orthogonal (d.fixIsoW x) (d.restrictFix x hx).nondeg)
  rw [LinearMap.finrank_range_of_inj (injective_of_isNondeg _
    (d.restrictFix x hx).nondeg_QV)] at hcV
  rw [LinearMap.finrank_range_of_inj (injective_of_isNondeg _
    (d.restrictFix x hx).nondeg)] at hcW
  simp only [Module.finrank_prod, Module.finrank_fin_fun] at hcV hcW
  omega

/-- **`W''_x ≅ V''_x`**: `u ↦ (u, 0)` maps `(W'_x)^⊥ ⊆ W` isometrically onto `(V'_x)^⊥ ⊆ V`
(`V'_x = W'_x ⊕ Z`, `fixIsoV = fixIsoW × id`; both have the same dimension,
`finrank_rangeOrth_fixIsoV`). -/
def rangeOrthFixIsoVEquiv :
    (d.QW.comp (rangeOrth (d.fixIsoW x)).subtype).IsometryEquiv
      (d.QV.comp (rangeOrth (d.fixIsoV hx)).subtype) :=
  let f : rangeOrth (d.fixIsoW x) →ₗ[F] rangeOrth (d.fixIsoV hx) :=
    LinearMap.codRestrict _ (LinearMap.inl F _ _ ∘ₗ (rangeOrth (d.fixIsoW x)).subtype) fun u => by
      refine LinearMap.BilinForm.mem_orthogonal_iff.2 ?_
      rintro _ ⟨v, rfl⟩
      change bform (d.QW.prod d.QZ) (d.fixIsoW x v.1, v.2) ((u : Fin d.m → F), 0) = 0
      rw [bform_prod, map_zero, add_zero]
      exact (LinearMap.BilinForm.mem_orthogonal_iff.1 u.property) _ ⟨v.1, rfl⟩
  have hinj : Function.Injective f := fun u u' h =>
    Subtype.ext (congrArg Prod.fst (congrArg Subtype.val h))
  { toLinearEquiv := LinearEquiv.ofBijective f ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (d.finrank_rangeOrth_fixIsoV hx).symm).1 hinj⟩
    map_app' := fun u => by
      change d.QW.prod d.QZ ((u : Fin d.m → F), 0) = d.QW u
      simp }

/-- `V''_x` is a hyperbolic plane iff `W''_x` is. -/
theorem isHypPlane_rangeOrth_fixIsoV_iff :
    IsHypPlane (d.QV.comp (rangeOrth (d.fixIsoV hx)).subtype) ↔
      IsHypPlane (d.QW.comp (rangeOrth (d.fixIsoW x)).subtype) :=
  ⟨isHypPlane_of_isometryEquiv (d.rangeOrthFixIsoVEquiv hx).symm,
    isHypPlane_of_isometryEquiv (d.rangeOrthFixIsoVEquiv hx)⟩

variable {d} in
/-- `T_x(F) ≃ txAmb` is inducing (both carry the topology of `C(W)^×`). -/
theorem isInducing_txAmbEquiv : Topology.IsInducing (d.txAmbEquiv x) := by
  have h : (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal :
      Topology.IsInducing fun t : ↥(d.torusOf x) => ((t : ↥(GSpin d.QW)) :
        (CliffordAlgebra d.QW)ˣ)) = _ := rfl
  have hc : (fun t : ↥(d.torusOf x) => ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)) =
      Subtype.val ∘ (d.txAmbEquiv x) := rfl
  exact (Topology.IsInducing.of_comp_iff Topology.IsInducing.subtypeVal).1
    (hc ▸ Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal)

variable {d} in
/-- **The centralizer of an elliptic regular `s ∈ T_x(F)` is compact modulo `F^×`**: there is a
compact `C ⊆ T_x(F)` with every `t ∈ T_x(F)` commuting with `s` of the form `k c`, `k ∈ C`, `c` a
scalar. -/
theorem exists_isCompact_of_mem_txEllRegSet {s : ↥(d.torusOf x)} (hs : s ∈ d.txEllRegSet x) :
    ∃ C : Set ↥(d.torusOf x), IsCompact C ∧ ∀ t : ↥(d.torusOf x), Commute t s →
      ∃ k ∈ C, ∃ c : Fˣ, (t : ↥(GSpin d.QW)) = k * scalarGSpin d.QW c := by
  set e := d.txAmbEquiv x
  have : LocallyCompactSpace ↥(d.txAmb x) := by
    have : IsClosed (d.txAmb x : Set (CliffordAlgebra d.QW)ˣ) := by
      have h := (isClosed_GSpin d.QW).isClosedEmbedding_subtypeVal.isClosedMap _
        (d.isClosed_torusOf x)
      convert h using 1
      exact Subgroup.coe_map _ _
    exact this.locallyCompactSpace
  obtain ⟨K, hK, hKs⟩ := exists_isCompact_subset_mul_of_isCompact_image_mk _ hs.2
  refine ⟨e ⁻¹' K, (isInducing_txAmbEquiv.isCompact_preimage_iff (by simp)).2 hK,
    fun t ht => ?_⟩
  have hct : e t ∈ Subgroup.centralizer ({e s} : Set ↥(d.txAmb x)) :=
    Subgroup.mem_centralizer_singleton_iff.2 (ht.map e)
  obtain ⟨k, hk, n, hn, hkn⟩ := hKs _ hct
  obtain ⟨m, hm, rfl⟩ := hn
  obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.1 hm
  refine ⟨e.symm k, by simpa using hk, c, ?_⟩
  have : t = e.symm k * m := by
    apply e.injective
    rw [map_mul, e.apply_symm_apply, hkn]
    rfl
  rw [this, Subgroup.coe_mul, ← hc]

include hx in
/-- **`W''_x` is not a hyperbolic plane when `T_x(F)` has an elliptic regular element `s`**:
otherwise, with a hyperbolic pair `f, f'` of `W''_x`, `P(x)` and `P(s)` (both the identity on
`W'_x`) are diagonal on `f, f'` (`exists_eigen_hypPair_of_fix`), so the lifts `h(c)` of the
hyperbolic torus (`hypGSpin`: `P(h(c)) = c` on `f`, `c⁻¹` on `f'`, `1` on `W'_x`) lie in `T_x(F)`
and commute with `s` (`commute_hypUnit`); but `t ↦ polar(f', P(t) f)` is unchanged by scalars and
bounded on a compact set meeting every `F^×`-coset of the centralizer of `s`
(`exists_isCompact_of_mem_txEllRegSet`), while it takes the value `c` at `h(c)`. -/
theorem not_isHypPlane_rangeOrth_fixIsoW (hell : (d.txEllRegSet x).Nonempty) :
    ¬ IsHypPlane (d.QW.comp (rangeOrth (d.fixIsoW x)).subtype) := by
  classical
  obtain ⟨s, hs⟩ := hell
  intro hH
  have hr : LinearMap.range (d.fixIsoW x).toLinearMap = fixedSub x := by
    change LinearMap.range ((fixedSub x).subtype ∘ₗ (d.fixEquiv x).toLinearMap) = _
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  have hUeq : rangeOrth (d.fixIsoW x) = (bform d.QW).orthogonal (fixedSub x) := by
    rw [rangeOrth, hr]
  have hc : IsCompl (fixedSub x) ((bform d.QW).orthogonal (fixedSub x)) := by
    rw [← hUeq, ← hr]; exact isCompl_range_orthogonal (d.fixIsoW x) (d.restrictFix x hx).nondeg
  have h2 : finrank F ↥((bform d.QW).orthogonal (fixedSub x)) = 2 := by rw [← hUeq]; exact hH.1
  -- a hyperbolic pair `u, f''` of `W''_x`
  obtain ⟨I, hI, hIdim⟩ := exists_wittIndex (d.QW.comp (rangeOrth (d.fixIsoW x)).subtype)
  rw [hH.2.2] at hIdim
  obtain ⟨u, huI, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := I) (by
    rintro rfl; rw [finrank_bot] at hIdim; exact zero_ne_one hIdim)
  obtain ⟨f'', hf''0, hpol⟩ := exists_hyperbolicPair_of_isotropic hH.2.1 hu0 (hI u huI)
  have hu0' : d.QW (u : Fin d.m → F) = 0 := hI u huI
  have hf0' : d.QW (f'' : Fin d.m → F) = 0 := hf''0
  have hp : QuadraticMap.polar d.QW (u : Fin d.m → F) (f'' : Fin d.m → F) = 1 := by
    rw [← hpol]; rfl
  have hp' : QuadraticMap.polar d.QW (f'' : Fin d.m → F) u = 1 := by
    rw [QuadraticMap.polar_comm, hp]
  have hpuu : QuadraticMap.polar d.QW (u : Fin d.m → F) u = 0 := by
    rw [QuadraticMap.polar_self, hu0', smul_zero]
  have huU : (u : Fin d.m → F) ∈ (bform d.QW).orthogonal (fixedSub x) := hUeq ▸ u.property
  have hfU : (f'' : Fin d.m → F) ∈ (bform d.QW).orthogonal (fixedSub x) := hUeq ▸ f''.property
  have hpW : ∀ v ∈ (bform d.QW).orthogonal (fixedSub x), ∀ a ∈ fixedSub x,
      QuadraticMap.polar d.QW v a = 0 := fun v hv a ha => by
    rw [polar_eq_two_mul_bform, QuadraticMap.associated_isSymm, hv a ha, mul_zero]
  obtain ⟨μ, hμ0, hPf, hPf'⟩ := exists_eigen_hypPair x hc h2 huU hfU hu0' hf0' hp
  obtain ⟨ν, hν0, hSf, hSf'⟩ := exists_eigen_hypPair_of_fix (s : ↥(GSpin d.QW))
    (A := fixedSub x) (fun a ha => s.property.2 a ha) hc h2 huU hfU hu0' hf0' hp
  -- the hyperbolic torus of `W''_x` lies in `T_x(F)` and commutes with `s`
  have key : ∀ c : Fˣ, ∃ t : ↥(d.torusOf x), Commute t s ∧
      specP d.QW (t : ↥(GSpin d.QW)) (u : Fin d.m → F) = (c : F) • (u : Fin d.m → F) := by
    intro c
    set t := hypGSpin (Q := d.QW) hu0' hf0' hp c⁻¹ with htdef
    have hcx := commute_hypUnit (Q := d.QW) hu0' hf0' hp (g := x) (s := Units.mk0 μ hμ0)
      (by simpa using hPf) (by simpa using hPf') c⁻¹
    have hcs := commute_hypUnit (Q := d.QW) hu0' hf0' hp (g := (s : ↥(GSpin d.QW)))
      (s := Units.mk0 ν hν0) (by simpa using hSf) (by simpa using hSf') c⁻¹
    have htx : t ∈ d.torusOf x := by
      refine ⟨?_, fun v hv => ?_⟩
      · change t ∈ Subgroup.centralizer {x}
        rw [Subgroup.mem_centralizer_singleton_iff]
        exact Subtype.ext (Units.ext hcx.eq.symm)
      · have h1 : QuadraticMap.polar d.QW (f'' : Fin d.m → F) v = 0 := hpW _ hfU v hv
        have h2 : QuadraticMap.polar d.QW (u : Fin d.m → F) v = 0 := hpW _ huU v hv
        rw [htdef, specP_hypGSpin, h1, h2]
        simp
    refine ⟨⟨t, htx⟩, Subtype.ext (Subtype.ext (Units.ext hcs.eq.symm)), ?_⟩
    change specP d.QW t (u : Fin d.m → F) = _
    rw [htdef, specP_hypGSpin, hp', hpuu]
    simp only [inv_inv, one_smul]
    module
  -- boundedness on a compact set meeting every coset of `F^×` in the centralizer of `s`
  obtain ⟨C, hC, hcov⟩ := exists_isCompact_of_mem_txEllRegSet hs
  have hn : Continuous fun t : ↥(d.torusOf x) =>
      ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have hPc : Continuous fun t : ↥(d.torusOf x) =>
      specP d.QW (t : ↥(GSpin d.QW)) (u : Fin d.m → F) := by
    simp only [specP_apply_eq]
    exact (IsModuleTopology.continuous_of_linearMap (CliffordAlgebra.ιInv d.QW)).comp
      ((Units.continuous_val.comp hn).mul (continuous_const.mul (Units.continuous_coe_inv.comp hn)))
  have hφc : Continuous fun t : ↥(d.torusOf x) =>
      QuadraticMap.polar d.QW (f'' : Fin d.m → F) (specP d.QW (t : ↥(GSpin d.QW)) u) :=
    (LinearMap.continuous_of_finiteDimensional (QuadraticMap.polarBilin d.QW _)).comp hPc
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn hφc.continuousOn
  obtain ⟨c, hcR⟩ := NormedField.exists_lt_norm F (max R 1)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hcR
    linarith [le_max_right R 1]
  obtain ⟨t, hts, htu⟩ := key (Units.mk0 c hc0)
  obtain ⟨k, hk, a, hka⟩ := hcov t hts
  have hb := hR k hk
  have hkt : specP d.QW (k : ↥(GSpin d.QW)) (u : Fin d.m → F) =
      specP d.QW (t : ↥(GSpin d.QW)) u := by
    rw [hka]; simp only [map_mul, specP_scalarGSpin_eq_one, mul_one]
  rw [hkt, htu, Units.val_mk0, QuadraticMap.polar_smul_right, hp', smul_eq_mul, mul_one] at hb
  linarith [le_max_left R 1]

include hx in
/-- **`V''_x` is not a hyperbolic plane when `T_x(F)` has an elliptic regular element**
(`V''_x ≅ W''_x`, `not_isHypPlane_rangeOrth_fixIsoW`). -/
theorem not_isHypPlane_rangeOrth_fixIsoV (hell : (d.txEllRegSet x).Nonempty) :
    ¬ IsHypPlane (d.QV.comp (rangeOrth (d.fixIsoV hx)).subtype) :=
  fun h => d.not_isHypPlane_rangeOrth_fixIsoW hx hell ((d.isHypPlane_rangeOrth_fixIsoV_iff hx).1 h)

end Complement

/-! ## 3. The extended Levi datum and the inclusions into its Levi subgroup -/

section Extend

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- The basis of `W` extending the weight basis of `W'_x` of `L'` by a basis of `(W'_x)^⊥`. -/
abbrev extBW (L' : (d.restrictFix x hx).FlagLeviDatum) :
    Basis (L'.ιW ⊕ Fin (finrank F (rangeOrth (d.fixIsoW x)))) F (Fin d.m → F) :=
  extBasis (d.fixIsoW x) (d.restrictFix x hx).nondeg L'.bW

/-- The basis of `V` extending the weight basis of `V'_x` of `L'` by a basis of `(V'_x)^⊥`. -/
abbrev extBV (L' : (d.restrictFix x hx).FlagLeviDatum) :
    Basis (L'.ιV ⊕ Fin (finrank F (rangeOrth (d.fixIsoV hx)))) F d.V :=
  extBasis (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV L'.bV

/-- **The Levi datum of `G` extending a Levi datum `L'` of `G'_x`**: the gradings of `L'` on
`W'_x`, `V'_x`, extended by weight `0` on `W''_x = (W'_x)^⊥` and `V''_x = (V'_x)^⊥`; its flags are
those of the extended gradings, of the same lengths as those of `L'` (`extendFix_FW_len`).  At a
point `y = centProd (g', s₁, s₂)` with `L'.M = M(g')` it is a presentation of `M(y) = Z_G(A_{G_y})`
(BP §5.2, p. 109; §5.7, p. 124; `isMx_extendFix`).  The two hypotheses say that the weight-`0`
spaces `W'_{x,0} ⊕ W''_x`, `V'_{x,0} ⊕ V''_x` are not hyperbolic planes. -/
def extendFix (L' : (d.restrictFix x hx).FlagLeviDatum)
    (rW : ¬ IsHypPlane (d.QW.comp (wtSpan (d.extBW hx L') (Sum.elim L'.wtW 0) 0).subtype))
    (rV : ¬ IsHypPlane (d.QV.comp (wtSpan (d.extBV hx L') (Sum.elim L'.wtV 0) 0).subtype)) :
    d.ReducedLeviDatum :=
  ReducedLeviDatum.ofGrading (d.extBW hx L') (Sum.elim L'.wtW 0)
    (L'.hsW.isWtGrading.extend (d.fixIsoW x) (d.restrictFix x hx).nondeg L'.bW)
    (d.extBV hx L') (Sum.elim L'.wtV 0)
    (L'.hsV.isWtGrading.extend (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV L'.bV) rW rV


/-- **The extended datum is reduced on `W`** (`x` semisimple; `L'` reduced; `T_x(F)` has an
elliptic regular element): the weight-`0` space is `W'_{x,0} ⊕ W''_x`, where `W'_{x,0}` and
`W''_x` are not hyperbolic planes (`not_isHypPlane_rangeOrth_fixIsoW`) and `W''_x` has even
dimension. -/
theorem not_isHypPlane_extBW (L' : (d.restrictFix x hx).ReducedLeviDatum)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : (d.txEllRegSet x).Nonempty) :
    ¬ IsHypPlane (d.QW.comp
      (wtSpan (d.extBW hx L'.toFlagLeviDatum) (Sum.elim L'.wtW 0) 0).subtype) :=
  not_isHypPlane_wtSpan_extBasis_zero _ _ _ L'.reducedW
    (d.not_isHypPlane_rangeOrth_fixIsoW hx hell) (d.even_finrank_rangeOrth_fixIsoW hx hxss)

/-- **The extended datum is reduced on `V`**: as `not_isHypPlane_extBW`, with the weight-`0` space
`V'_{x,0} ⊕ V''_x` (`not_isHypPlane_rangeOrth_fixIsoV`). -/
theorem not_isHypPlane_extBV (L' : (d.restrictFix x hx).ReducedLeviDatum)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : (d.txEllRegSet x).Nonempty) :
    ¬ IsHypPlane (d.QV.comp
      (wtSpan (d.extBV hx L'.toFlagLeviDatum) (Sum.elim L'.wtV 0) 0).subtype) :=
  not_isHypPlane_wtSpan_extBasis_zero _ _ _ L'.reducedV
    (d.not_isHypPlane_rangeOrth_fixIsoV hx hell)
    (by rw [d.finrank_rangeOrth_fixIsoV hx]; exact d.even_finrank_rangeOrth_fixIsoW hx hxss)

variable {d hx}
variable {L' : (d.restrictFix x hx).FlagLeviDatum}
  {rW : ¬ IsHypPlane (d.QW.comp (wtSpan (d.extBW hx L') (Sum.elim L'.wtW 0) 0).subtype)}
  {rV : ¬ IsHypPlane (d.QV.comp (wtSpan (d.extBV hx L') (Sum.elim L'.wtV 0) 0).subtype)}

theorem extendFix_M : (d.extendFix hx L' rW rV).M =
    d.flagLeviG (d.extBW hx L') (Sum.elim L'.wtW 0) (d.extBV hx L') (Sum.elim L'.wtV 0) := rfl

@[simp] theorem extendFix_FW_len : (d.extendFix hx L' rW rV).FW.len = L'.FW.len := rfl

@[simp] theorem extendFix_FV_len : (d.extendFix hx L' rW rV).FV.len = L'.FV.len := rfl

/-- **`fixEmbed(L'.M) ⊆ L.M`.** -/
theorem fixEmbed_mem_extendFix_M {g' : ↥(d.restrictFix x hx).G} (hg' : g' ∈ L'.M) :
    d.fixEmbed hx g' ∈ (d.extendFix hx L' rW rV).M := by
  refine ⟨Subgroup.mem_comap.2 ?_, Subgroup.mem_comap.2 ?_⟩
  · rw [fst_fixEmbed]
    exact map_mem_flagLevi_extBasis _ _ _ hg'.1
  · rw [snd_fixEmbed]
    exact map_mem_flagLevi_extBasis _ _ _ hg'.2

theorem map_fixEmbed_le_extendFix_M : L'.M.map (d.fixEmbed hx) ≤ (d.extendFix hx L' rW rV).M := by
  rintro _ ⟨g', hg', rfl⟩
  exact fixEmbed_mem_extendFix_M hg'

/-- **`T_x × T_x ⊆ L.M`**: `(t₁, incl t₂)` fixes `W'_x` and `V'_x` pointwise. -/
theorem pair_incl_mem_extendFix_M {t₁ t₂ : ↥(GSpin d.QW)} (ht₁ : t₁ ∈ d.torusOf x)
    (ht₂ : t₂ ∈ d.torusOf x) : d.pair (t₁, d.incl t₂) ∈ (d.extendFix hx L' rW rV).M := by
  refine ⟨Subgroup.mem_comap.2 ?_, Subgroup.mem_comap.2 ?_⟩
  · rw [fst_pair]
    exact mem_flagLevi_extBasis_of_fix _ (d.restrictFix x hx).nondeg _
      fun v => ht₁.2 _ (d.fixIsoW_mem x v)
  · rw [snd_pair]
    refine mem_flagLevi_extBasis_of_fix _ (d.restrictFix x hx).nondeg_QV _ fun v => ?_
    rw [fixIsoV_apply, specP_incl_apply, ht₂.2 _ (d.fixIsoW_mem x v.1)]

/-- **`centProd (g', t₁, t₂) ∈ L.M`** for `g' ∈ L'.M`. -/
theorem centProd_mem_extendFix_M {g' : ↥(d.restrictFix x hx).G} (hg' : g' ∈ L'.M)
    (t : ↥(d.torusOf x) × ↥(d.torusOf x)) :
    d.centProd hx (g', t) ∈ (d.extendFix hx L' rW rV).M := by
  rw [centProd_apply]
  exact Subgroup.mul_mem _ (fixEmbed_mem_extendFix_M hg')
    (pair_incl_mem_extendFix_M t.1.property t.2.property)

/-- **`fixEmbed(A_{M'}(F)) ⊆ A_M(F)`** for the extended datum. -/
theorem fixEmbed_mem_AMF_extendFix {L' : (d.restrictFix x hx).ReducedLeviDatum}
    {rW : ¬ IsHypPlane (d.QW.comp
      (wtSpan (d.extBW hx L'.toFlagLeviDatum) (Sum.elim L'.wtW 0) 0).subtype)}
    {rV : ¬ IsHypPlane (d.QV.comp
      (wtSpan (d.extBV hx L'.toFlagLeviDatum) (Sum.elim L'.wtV 0) 0).subtype)}
    {a : ↥(d.restrictFix x hx).G} (ha : a ∈ L'.AMF) :
    d.fixEmbed hx a ∈ (d.extendFix hx L'.toFlagLeviDatum rW rV).AMF := by
  rw [ReducedLeviDatum.mem_AMF_iff] at ha ⊢
  rw [fst_fixEmbed, snd_fixEmbed]
  exact ⟨map_mem_wtScalar_extBasis _ _ _ ha.1, map_mem_wtScalar_extBasis _ _ _ ha.2⟩

end Extend

/-! ## 4. `K_x = fixEmbed(K')` -/

section Kx

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
variable {L' : (d.restrictFix x hx).FlagLeviDatum}
  {rW : ¬ IsHypPlane (d.QW.comp (wtSpan (d.extBW hx L') (Sum.elim L'.wtW 0) 0).subtype)}
  {rV : ¬ IsHypPlane (d.QV.comp (wtSpan (d.extBV hx L') (Sum.elim L'.wtV 0) 0).subtype)}

/-- **`K_x = fixEmbed(K')` gives the Iwasawa decompositions of `G_x(F)`** for the parabolic
subgroups `P ∩ G_x`, `P ∈ 𝒫(L.M)`, `L = extendFix L'`, provided every such `P` contains
`fixEmbed(P')` for some `P' ∈ 𝒫(L'.M)` (`hpar`): `G_x(F) = fixEmbed(G'_x(F)) (T_x × T_x)(F)`
(`range_centProd`), `G'_x(F) = P' K'`, and `T_x × T_x ⊆ L.M ⊆ P` commutes with `fixEmbed`.
`K_x` is not a maximal compact subgroup of `G_x(F)` (it misses the compact part of
`T_x × T_x`); the Iwasawa decomposition puts the torus part in the parabolic factor.

`hpar` is a hypothesis, not derived here.  It holds when `L'` is reduced: the members of the
isotropic flags defining `P ∈ 𝒫(L.M)` are stable under `A_{L.M}`, hence sums of weight spaces;
their intersections with the weight-`0` spaces `W'_{x,0} ⊕ W''_x`, `V'_{x,0} ⊕ V''_x` are
isotropic and stable under the special orthogonal groups of these spaces, onto which `L.M` maps
(Hilbert 90), hence zero, these spaces not being hyperbolic planes.  So the flags lie in `W'_x`,
`V'_x`, and their stabilizer in `G'_x` is a parabolic `P'` with Levi `L'.M` and
`fixEmbed(P') ⊆ P`. -/
def gxIwasawaKOfFix (K' : (d.restrictFix x hx).IwasawaK L')
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hpar : ∀ P ∈ d.parabolics (d.extendFix hx L' rW rV).M,
      ∃ P' ∈ (d.restrictFix x hx).parabolics L'.M, P'.map (d.fixEmbed hx) ≤ P) :
    d.GxIwasawaK x (d.extendFix hx L' rW rV).M where
  K := K'.K.map (d.fixEmbed hx)
  le_centralizer := by
    rintro _ ⟨k, -, rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.2 (d.fixEmbed_commute_diag hx k)
  isCompact := by
    rw [Subgroup.coe_map]
    exact K'.isCompact.image (d.continuous_fixEmbed hx)
  mul_eq P hP g hg := by
    rw [← d.range_centProd hx hxss] at hg
    obtain ⟨⟨h, t⟩, rfl⟩ := hg
    obtain ⟨P', hP', hle⟩ := hpar P hP
    obtain ⟨p', hp', k', hk', rfl⟩ := K'.mul_eq P' hP' h
    have hτ : d.pair ((t.1 : ↥(GSpin d.QW)), d.incl (t.2 : ↥(GSpin d.QW))) ∈ P := by
      obtain ⟨FW, FV, rfl, hL⟩ := hP
      exact hL.le (pair_incl_mem_extendFix_M t.1.property t.2.property)
    refine ⟨d.fixEmbed hx p' * d.pair ((t.1 : ↥(GSpin d.QW)), d.incl (t.2 : ↥(GSpin d.QW))),
      P.mul_mem (hle ⟨p', hp', rfl⟩) hτ, d.fixEmbed hx k', ⟨k', hk', rfl⟩, ?_⟩
    rw [centProd_apply, map_mul, mul_assoc, mul_assoc,
      (d.commute_fixEmbed_pair_incl hx k' t.1.property t.2.property).eq]

theorem gxIwasawaKOfFix_K (K' : (d.restrictFix x hx).IwasawaK L')
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hpar : ∀ P ∈ d.parabolics (d.extendFix hx L' rW rV).M,
      ∃ P' ∈ (d.restrictFix x hx).parabolics L'.M, P'.map (d.fixEmbed hx) ≤ P) :
    (gxIwasawaKOfFix K' hxss hpar).K = K'.K.map (d.fixEmbed hx) := rfl

/-- **`K_x = fixEmbed(K')` is admissible** (`GxIwasawaK.IsSpecialVia`) when `K'` is special.
`hpar` is the hypothesis of `gxIwasawaKOfFix`, not derived here (see there for why it holds). -/
theorem isSpecialVia_gxIwasawaKOfFix (K' : (d.restrictFix x hx).GoodK L') (hK' : K'.IsSpecial)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hpar : ∀ P ∈ d.parabolics (d.extendFix hx L' rW rV).M,
      ∃ P' ∈ (d.restrictFix x hx).parabolics L'.M, P'.map (d.fixEmbed hx) ≤ P) :
    (gxIwasawaKOfFix K'.toIwasawaK hxss hpar).IsSpecialVia hx :=
  ⟨L', K', hK', map_fixEmbed_le_extendFix_M, le_rfl⟩

end Kx

/-! ## 5. Compactness of the centralizer at a read point -/

section ReadCompact

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

variable (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **`L = extendFix L'` is `M(y)` at a read point** `y = centProd (g', s₁, s₂)` (`IsMx`), for
`L'` with `L'.M = M(g')` in `G'_x` and `s₁`, `s₂` elliptic regular in `T_x`, `y` regular in `G`,
given that `G_y(F)` is the image of `(G'_x)_{g'}(F) × (T_x)_{s₁}(F) × (T_x)_{s₂}(F)` (`hcent`).
`y ∈ L.M` (`centProd_mem_extendFix_M`); `G_y(F)` is compact modulo `A_M(F)`: a compact set meeting
every coset of `A_{M'}(F)` in `(G'_x)_{g'}(F)` (`IsMx` for `L'`) and of `F^×` in each
`(T_x)_{sᵢ}(F)` (`exists_isCompact_of_mem_txEllRegSet`) maps to one meeting every coset of
`A_M(F)`, since `fixEmbed(A_{M'}(F)) ⊆ A_M(F)` (`fixEmbed_mem_AMF_extendFix`) and the scalars of
`T_x × T_x` map to the central scalars of `G`.

`hcent` is a hypothesis, not derived here.  It holds because `y` is regular in `G`: `G_y` is then
a torus containing `diag x`, so `G_y ⊆ G_x`; the preimage `Q` of `G_y` in `G'_x × T_x × T_x` is an
extension of the torus `G_y` by the torus `ker centProd`, hence connected, so the map
`q ↦ q (g', s₁, s₂) q⁻¹ (g', s₁, s₂)⁻¹`, a homomorphism from `Q` to the finite group of elements
of order dividing `2` of `ker centProd`, is trivial; Hilbert 90 for the split torus
`ker centProd` gives the statement on `F`-points.  Without regularity of `y` an element of the
centralizer may conjugate `s₁` to `−s₁`.  `hyreg` is an assumption on the point: regularity of
`y` in `G` does not follow from that of `g'`, `s₁`, `s₂` in their factors (eigenvalues may
coincide across factors), and BP's `θ_f` is only read at regular points. -/
theorem isMx_extendFix {L' : (d.restrictFix x hx).ReducedLeviDatum}
    {rW : ¬ IsHypPlane (d.QW.comp
      (wtSpan (d.extBW hx L'.toFlagLeviDatum) (Sum.elim L'.wtW 0) 0).subtype)}
    {rV : ¬ IsHypPlane (d.QV.comp
      (wtSpan (d.extBV hx L'.toFlagLeviDatum) (Sum.elim L'.wtV 0) 0).subtype)}
    {g' : ↥(d.restrictFix x hx).G} (hL' : L'.IsMx g')
    {s₁ s₂ : ↥(d.torusOf x)} (hs₁ : s₁ ∈ d.txEllRegSet x) (hs₂ : s₂ ∈ d.txEllRegSet x)
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hcent : ∀ z ∈ d.centG (d.centProd hx (g', (s₁, s₂))),
      ∃ h ∈ (d.restrictFix x hx).centG g', ∃ t₁ t₂ : ↥(d.torusOf x),
        Commute t₁ s₁ ∧ Commute t₂ s₂ ∧ z = d.centProd hx (h, (t₁, t₂))) :
    (d.extendFix hx L'.toFlagLeviDatum rW rV).IsMx (d.centProd hx (g', (s₁, s₂))) := by
  set L := d.extendFix hx L'.toFlagLeviDatum rW rV
  set y := d.centProd hx (g', (s₁, s₂))
  refine ⟨hyreg, centProd_mem_extendFix_M hL'.mem _, ?_⟩
  have := hL'.compact
  have := (d.restrictFix x hx).locallyCompactSpace_centG g'
  obtain ⟨C', hC', hC'cov⟩ := CosetSpace.exists_isCompact_forall_eq_mul (L'.AGx g').subtype
  obtain ⟨C₁, hC₁, hC₁cov⟩ := exists_isCompact_of_mem_txEllRegSet hs₁
  obtain ⟨C₂, hC₂, hC₂cov⟩ := exists_isCompact_of_mem_txEllRegSet hs₂
  set D₁ := C₁ ∩ (Subgroup.centralizer {s₁} : Set ↥(d.torusOf x))
  set D₂ := C₂ ∩ (Subgroup.centralizer {s₂} : Set ↥(d.torusOf x))
  have hD₁ : IsCompact D₁ := hC₁.inter_right (Set.isClosed_centralizer _)
  have hD₂ : IsCompact D₂ := hC₂.inter_right (Set.isClosed_centralizer _)
  set f : ↥((d.restrictFix x hx).centG g') × (↥(d.torusOf x) × ↥(d.torusOf x)) → ↥d.G :=
    fun p => d.centProd hx ((p.1 : ↥(d.restrictFix x hx).G), p.2)
  have hf : Continuous f := (d.continuous_centProd hx).comp
    ((continuous_subtypeVal.comp _root_.continuous_fst).prodMk _root_.continuous_snd)
  set D := f '' (C' ×ˢ (D₁ ×ˢ D₂))
  have hD : IsCompact D := (hC'.prod (hD₁.prod hD₂)).image hf
  have hDΓ : IsCompact ((d.centG y).subtype ⁻¹' D) :=
    (d.isClosedEmbedding_centG y).isCompact_preimage hD
  refine CosetSpace.compactSpace_of_forall_eq_mul (L.AGx y).subtype hDΓ fun z => ?_
  obtain ⟨h, hh, t₁, t₂, ht₁, ht₂, hz⟩ := hcent z z.property
  obtain ⟨a', c', hc', hhc⟩ := hC'cov ⟨h, hh⟩
  obtain ⟨k₁, hk₁, c₁, hkc₁⟩ := hC₁cov t₁ ht₁
  obtain ⟨k₂, hk₂, c₂, hkc₂⟩ := hC₂cov t₂ ht₂
  have et₁ : t₁ = d.txScalar x c₁ * k₁ :=
    Subtype.ext (by rw [hkc₁, Subgroup.coe_mul, coe_txScalar, scalarGSpin_commute])
  have et₂ : t₂ = d.txScalar x c₂ * k₂ :=
    Subtype.ext (by rw [hkc₂, Subgroup.coe_mul, coe_txScalar, scalarGSpin_commute])
  have eh : h = (((L'.AGx g').subtype a' : ↥((d.restrictFix x hx).centG g')) :
      ↥(d.restrictFix x hx).G) * c' :=
    by simpa using congrArg Subtype.val hhc
  have hcom : ∀ (k t s : ↥(d.torusOf x)) (c : Fˣ), t = d.txScalar x c * k → Commute t s →
      Commute k s := by
    intro k t s c he hts
    have hk : k = (d.txScalar x c)⁻¹ * t := by rw [he, inv_mul_cancel_left]
    rw [hk]
    refine Commute.mul_left (Commute.inv_left ?_) hts
    exact Subtype.ext (scalarGSpin_commute _ _ _)
  have hk₁s : Commute k₁ s₁ := hcom k₁ t₁ s₁ c₁ et₁ ht₁
  have hk₂s : Commute k₂ s₂ := hcom k₂ t₂ s₂ c₂ et₂ ht₂
  set cc := d.centProd hx (((c' : ↥((d.restrictFix x hx).centG g')) :
    ↥(d.restrictFix x hx).G), (k₁, k₂))
  set aa := d.centProd hx ((((L'.AGx g').subtype a' : ↥((d.restrictFix x hx).centG g')) :
    ↥(d.restrictFix x hx).G), (d.txScalar x c₁, d.txScalar x c₂))
  have hcc : cc ∈ d.centG y := by
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    refine (Commute.map ?_ (d.centProd hx)).eq.symm
    refine Prod.ext_iff.2 ⟨(Subgroup.mem_centralizer_singleton_iff.1 c'.property).symm,
      Prod.ext_iff.2 ⟨hk₁s.eq.symm, hk₂s.eq.symm⟩⟩
  have hz : (z : ↥d.G) = aa * cc := by
    rw [hz, ← map_mul, eh, et₁, et₂]
    rfl
  have haa : aa ∈ d.centG y := by
    have : aa = (z : ↥d.G) * cc⁻¹ := by rw [hz, mul_inv_cancel_right]
    rw [this]
    exact mul_mem z.property (inv_mem hcc)
  have haaM : aa ∈ L.AMF := by
    have e : aa = d.fixEmbed hx (((L'.AGx g').subtype a' : ↥((d.restrictFix x hx).centG g')) :
        ↥(d.restrictFix x hx).G) * d.scalarPair c₁ c₂ := by
      simp only [aa, centProd_apply, coe_txScalar, incl_scalarGSpin]
      rfl
    rw [e]
    refine mul_mem (fixEmbed_mem_AMF_extendFix ((L'.mem_AGx).1 a'.property)) ?_
    exact scalars_le_AMF _ (scalarPair_mem_scalars _ _ _)
  refine ⟨⟨⟨aa, haa⟩, (L.mem_AGx).2 haaM⟩, ⟨cc, hcc⟩, ?_, Subtype.ext hz⟩
  exact ⟨(c', (k₁, k₂)), ⟨hc', ⟨hk₁, Subgroup.mem_centralizer_singleton_iff.2 hk₁s⟩,
    hk₂, Subgroup.mem_centralizer_singleton_iff.2 hk₂s⟩, rfl⟩

end ReadCompact

/-! ## 6. The presentation at a read point -/

section ReadPres

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **`extendFix` of the presentation of `G'_x` is `M(y)` at a read point**
`y = centProd (g', s₁, s₂)`: for the special presentation `p = (L', K')` that `thetaF` uses for
`G'_x` at `g'` (`thetaPres`), `L = extendFix L'` satisfies `IsMx y` (`isMx_extendFix`, with
`L'.M = M(g')` from `thetaPres_spec`).  The reducedness proofs `rW`, `rV` are arbitrary; they
exist when `s₁` is elliptic regular (`not_isHypPlane_extBW`, `not_isHypPlane_extBV`).
`hyreg` and `hcent` are as in `isMx_extendFix` (see there). -/
theorem isMx_extendFix_thetaPres {g' : ↥(d.restrictFix x hx).G}
    (hg' : g' ∈ regularSet (d.restrictFix x hx).G (d.restrictFix x hx).lie)
    {p : Σ L' : (d.restrictFix x hx).ReducedLeviDatum,
      (d.restrictFix x hx).GoodK L'.toFlagLeviDatum}
    (hp : (d.restrictFix x hx).thetaPres ((d.restrictFix x hx).centG g') = some p)
    {rW : ¬ IsHypPlane (d.QW.comp
      (wtSpan (d.extBW hx p.1.toFlagLeviDatum) (Sum.elim p.1.wtW 0) 0).subtype)}
    {rV : ¬ IsHypPlane (d.QV.comp
      (wtSpan (d.extBV hx p.1.toFlagLeviDatum) (Sum.elim p.1.wtV 0) 0).subtype)}
    {s₁ s₂ : ↥(d.torusOf x)} (hs₁ : s₁ ∈ d.txEllRegSet x) (hs₂ : s₂ ∈ d.txEllRegSet x)
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hcent : ∀ z ∈ d.centG (d.centProd hx (g', (s₁, s₂))),
      ∃ h ∈ (d.restrictFix x hx).centG g', ∃ t₁ t₂ : ↥(d.torusOf x),
        Commute t₁ s₁ ∧ Commute t₂ s₂ ∧ z = d.centProd hx (h, (t₁, t₂))) :
    (d.extendFix hx p.1.toFlagLeviDatum rW rV).IsMx (d.centProd hx (g', (s₁, s₂))) :=
  isMx_extendFix hx ((GGPData.thetaPres_spec hp).2 g' hg' rfl) hs₁ hs₂ hyreg hcent

/-- **`fixEmbed` of the special compact subgroup of the presentation of `G'_x` is admissible**:
for the special presentation `p = (L', K')` that `thetaF` uses for `G'_x` at `g'` (`thetaPres`),
`K_x = gxIwasawaKOfFix K'` satisfies `IsSpecialVia` (`isSpecialVia_gxIwasawaKOfFix`, with `K'`
special from `thetaPres_spec`).  `hpar` is stated on the Levi subgroup
`flagLeviG (extBW L') (wt ∪ 0) (extBV L') (wt ∪ 0)`, which is `(extendFix L' rW rV).M` for every
`rW`, `rV` (`extendFix_M`); it is the hypothesis of `gxIwasawaKOfFix` (see there). -/
theorem isSpecialVia_gxIwasawaKOfFix_thetaPres {g' : ↥(d.restrictFix x hx).G}
    {p : Σ L' : (d.restrictFix x hx).ReducedLeviDatum,
      (d.restrictFix x hx).GoodK L'.toFlagLeviDatum}
    (hp : (d.restrictFix x hx).thetaPres ((d.restrictFix x hx).centG g') = some p)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {rW : ¬ IsHypPlane (d.QW.comp
      (wtSpan (d.extBW hx p.1.toFlagLeviDatum) (Sum.elim p.1.wtW 0) 0).subtype)}
    {rV : ¬ IsHypPlane (d.QV.comp
      (wtSpan (d.extBV hx p.1.toFlagLeviDatum) (Sum.elim p.1.wtV 0) 0).subtype)}
    (hpar : ∀ P ∈ d.parabolics (d.flagLeviG (d.extBW hx p.1.toFlagLeviDatum) (Sum.elim p.1.wtW 0)
        (d.extBV hx p.1.toFlagLeviDatum) (Sum.elim p.1.wtV 0)),
      ∃ P' ∈ (d.restrictFix x hx).parabolics p.1.M, P'.map (d.fixEmbed hx) ≤ P) :
    (gxIwasawaKOfFix (rW := rW) (rV := rV) p.2.toIwasawaK hxss hpar).IsSpecialVia hx :=
  isSpecialVia_gxIwasawaKOfFix p.2 (GGPData.thetaPres_spec hp).1 hxss hpar

/-- **Some presentation of `M(y)` and some admissible `K_x` exist at a read point**
`y = centProd (g', s₁, s₂)`: `extendFix L'` and `fixEmbed(K')` for the presentation `(L', K')` of
`G'_x` at `g'` (`isMx_extendFix_thetaPres`, `isSpecialVia_gxIwasawaKOfFix_thetaPres`), with
reducedness from `s₁ ∈ txEllRegSet x`.  This only shows that the quantifier `∀ L Kx` in
`bp_prop_5_7_1_diag` (i) is not vacuous at such points; the existential forgets the
construction, and statements about `L`, `Kx` use the two theorems above.  `hpar`, `hyreg`,
`hcent` are hypotheses, not derived here (see `gxIwasawaKOfFix` and `isMx_extendFix`). -/
theorem exists_isMx_isSpecialVia
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G}
    (hg' : g' ∈ regularSet (d.restrictFix x hx).G (d.restrictFix x hx).lie)
    {p : Σ L' : (d.restrictFix x hx).ReducedLeviDatum,
      (d.restrictFix x hx).GoodK L'.toFlagLeviDatum}
    (hp : (d.restrictFix x hx).thetaPres ((d.restrictFix x hx).centG g') = some p)
    (hpar : ∀ P ∈ d.parabolics (d.flagLeviG (d.extBW hx p.1.toFlagLeviDatum) (Sum.elim p.1.wtW 0)
        (d.extBV hx p.1.toFlagLeviDatum) (Sum.elim p.1.wtV 0)),
      ∃ P' ∈ (d.restrictFix x hx).parabolics p.1.M, P'.map (d.fixEmbed hx) ≤ P)
    {s₁ s₂ : ↥(d.torusOf x)} (hs₁ : s₁ ∈ d.txEllRegSet x) (hs₂ : s₂ ∈ d.txEllRegSet x)
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hcent : ∀ z ∈ d.centG (d.centProd hx (g', (s₁, s₂))),
      ∃ h ∈ (d.restrictFix x hx).centG g', ∃ t₁ t₂ : ↥(d.torusOf x),
        Commute t₁ s₁ ∧ Commute t₂ s₂ ∧ z = d.centProd hx (h, (t₁, t₂))) :
    ∃ (L : d.ReducedLeviDatum) (Kx : d.GxIwasawaK x L.M),
      L.IsMx (d.centProd hx (g', (s₁, s₂))) ∧ Kx.IsSpecialVia hx ∧
        p.1.M.map (d.fixEmbed hx) ≤ L.M ∧ Kx.K = p.2.K.map (d.fixEmbed hx) :=
  have rW := d.not_isHypPlane_extBW hx p.1 hxss ⟨s₁, hs₁⟩
  have rV := d.not_isHypPlane_extBV hx p.1 hxss ⟨s₁, hs₁⟩
  ⟨d.extendFix hx p.1.toFlagLeviDatum rW rV, gxIwasawaKOfFix p.2.toIwasawaK hxss hpar,
    isMx_extendFix_thetaPres hx hg' hp hs₁ hs₂ hyreg hcent,
    isSpecialVia_gxIwasawaKOfFix_thetaPres hx hp hxss hpar, map_fixEmbed_le_extendFix_M, rfl⟩

end ReadPres

end GGPData

end GSpinGGP
