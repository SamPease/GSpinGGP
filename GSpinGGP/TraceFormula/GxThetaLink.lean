/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GxThetaBP
import GSpinGGP.TraceFormula.GxThetaRead

/-!
# Extending a Levi datum of `G'_x` to `G`, and `K_x` from a special compact subgroup of `G'_x`

WIP.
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

omit [FiniteDimensional K V₁] [FiniteDimensional K V₂] in
/-- An isometric embedding of a nondegenerate space is injective (any field). -/
theorem injective_toLinearMap_of_isNondeg (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) :
    Function.Injective j.toLinearMap := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => (isNondeg_iff Q₁).1 hj v fun w => ?_
  rw [← bform_isometry j]
  change bform Q₂ (j.toLinearMap v) (j w) = 0
  rw [hv, map_zero, LinearMap.zero_apply]

/-- **The basis `j(b) ∪ b^⊥` of `V₂`**: the image of a basis `b` of `V₁` under an isometric
embedding `j` of the nondegenerate `V₁`, completed by a basis of `j(V₁)^⊥`. -/
def extBasis (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) {ι : Type*} (b : Basis ι K V₁) :
    Basis (ι ⊕ Fin (finrank K (rangeOrth j))) K V₂ :=
  ((b.map (LinearEquiv.ofInjective j.toLinearMap
    (injective_toLinearMap_of_isNondeg j hj))).prod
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

omit [FiniteDimensional K V₁] [FiniteDimensional K V₂] in
theorem bform_map_orth {u : V₂} (hu : u ∈ rangeOrth j) (v : V₁) : bform Q₂ (j v) u = 0 :=
  (LinearMap.BilinForm.mem_orthogonal_iff.1 hu) _ ⟨v, rfl⟩

variable [Fintype ι] {wt : ι → ℤ} {n : ℕ}

/-- **The extended grading**: weights `wt` on `j(b)` and `0` on `j(V₁)^⊥`. -/
theorem IsWtGrading.extend (hg : IsWtGrading Q₁ b wt n) :
    IsWtGrading Q₂ (extBasis j hj b) (Sum.elim wt 0) n where
  orth i k h := by
    rcases i with i | i <;> rcases k with k | k
    · simpa [bform_isometry] using hg.orth i k (by simpa using h)
    · rw [extBasis_inl]; exact bform_map_orth j (extBasis_inr_mem j hj b k) _
    · rw [extBasis_inl, bform_comm]; exact bform_map_orth j (extBasis_inr_mem j hj b i) _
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
      rw [polar_eq_two_mul_bform, bform_map_orth j hu, mul_zero]]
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
    exact bform_map_orth j hu v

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

omit [FiniteDimensional K V₂] in
/-- The isometry `S ≅ j(S)` for a subspace `S` of `V₁`. -/
def isometryEquivMap (S : Submodule K V₁) :
    (Q₁.comp S.subtype).IsometryEquiv (Q₂.comp (S.map j.toLinearMap).subtype) where
  toLinearEquiv := Submodule.equivMapOfInjective _ (injective_toLinearMap_of_isNondeg j hj) S
  map_app' s := j.map_app s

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
    refine h₁ ⟨?_, ?_, ?_⟩
    · rw [← hH.1]; exact (isometryEquivMap j hj _).toLinearEquiv.finrank_eq
    · exact LeviAux.isNondeg_of_isometryEquiv (isometryEquivMap j hj _).symm hH.2.1
    · rw [QuadClassify.wittIndex_eq_of_isometryEquiv (isometryEquivMap j hj _)]; exact hH.2.2
  · have hA : A = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    rw [hA, bot_sup_eq] at hH
    exact h₂ hH

end GradingExtend

namespace GGPData

/-! ## 2. The extended Levi datum and the inclusions into its Levi subgroup -/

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

/-- **The Levi datum of `G` extending a Levi datum `L'` of `G'_x`** (BP §5.7, p. 124:
`M(y)_x = M(y) ∩ G_x`): the gradings of `L'` on `W'_x`, `V'_x`, extended by weight `0` on
`(W'_x)^⊥ = W''_x` and `(V'_x)^⊥`; its flags are the images of those of `L'` (same lengths).  The
two hypotheses say that the weight-`0` spaces `W'_{x,0} ⊕ W''_x`, `V'_{x,0} ⊕ W''_x` are not
hyperbolic planes. -/
def extendFix (L' : (d.restrictFix x hx).FlagLeviDatum)
    (rW : ¬ IsHypPlane (d.QW.comp (wtSpan (d.extBW hx L') (Sum.elim L'.wtW 0) 0).subtype))
    (rV : ¬ IsHypPlane (d.QV.comp (wtSpan (d.extBV hx L') (Sum.elim L'.wtV 0) 0).subtype)) :
    d.ReducedLeviDatum :=
  ReducedLeviDatum.ofGrading (d.extBW hx L') (Sum.elim L'.wtW 0)
    (L'.hsW.isWtGrading.extend (d.fixIsoW x) (d.restrictFix x hx).nondeg L'.bW)
    (d.extBV hx L') (Sum.elim L'.wtV 0)
    (L'.hsV.isWtGrading.extend (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV L'.bV) rW rV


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
  rw [LinearMap.finrank_range_of_inj (injective_toLinearMap_of_isNondeg _
    (d.restrictFix x hx).nondeg_QV)] at hcV
  rw [LinearMap.finrank_range_of_inj (injective_toLinearMap_of_isNondeg _
    (d.restrictFix x hx).nondeg)] at hcW
  simp only [Module.finrank_prod, Module.finrank_fin_fun] at hcV hcW
  omega

/-- **The extended datum is reduced** when `(W'_x)^⊥ = W''_x` and `(V'_x)^⊥` are not hyperbolic
planes (`x` semisimple; `L'` reduced): the weight-`0` spaces are `W'_{x,0} ⊕ W''_x` and
`V'_{x,0} ⊕ (V'_x)^⊥`, with the second summand of even dimension. -/
theorem not_isHypPlane_extBW (L' : (d.restrictFix x hx).ReducedLeviDatum)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW'' : ¬ IsHypPlane (d.QW.comp (rangeOrth (d.fixIsoW x)).subtype)) :
    ¬ IsHypPlane (d.QW.comp
      (wtSpan (d.extBW hx L'.toFlagLeviDatum) (Sum.elim L'.wtW 0) 0).subtype) :=
  not_isHypPlane_wtSpan_extBasis_zero _ _ _ L'.reducedW hW''
    (d.even_finrank_rangeOrth_fixIsoW hx hxss)

theorem not_isHypPlane_extBV (L' : (d.restrictFix x hx).ReducedLeviDatum)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hV'' : ¬ IsHypPlane (d.QV.comp (rangeOrth (d.fixIsoV hx)).subtype)) :
    ¬ IsHypPlane (d.QV.comp
      (wtSpan (d.extBV hx L'.toFlagLeviDatum) (Sum.elim L'.wtV 0) 0).subtype) :=
  not_isHypPlane_wtSpan_extBasis_zero _ _ _ L'.reducedV hV''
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

end Extend

/-! ## 3. `K_x = fixEmbed(K')` -/

section Kx

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
variable {L' : (d.restrictFix x hx).FlagLeviDatum}
  {rW : ¬ IsHypPlane (d.QW.comp (wtSpan (d.extBW hx L') (Sum.elim L'.wtW 0) 0).subtype)}
  {rV : ¬ IsHypPlane (d.QV.comp (wtSpan (d.extBV hx L') (Sum.elim L'.wtV 0) 0).subtype)}

/-- **`K_x = fixEmbed(K')` gives the Iwasawa decompositions of `G_x(F)`** for the parabolic
subgroups `P ∩ G_x`, `P ∈ 𝒫(L.M)`, `L = extendFix L'`, provided every such `P` contains
`fixEmbed(P')` for some `P' ∈ 𝒫(L'.M)` (`hpar`): `G_x(F) = fixEmbed(G'_x(F)) (T_x × T_x)(F)`
(`range_centProd`), `G'_x(F) = P' K'`, and `T_x × T_x ⊆ L.M ⊆ P` commutes with `fixEmbed`. -/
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

/-- **`K_x = fixEmbed(K')` is admissible** (`GxIwasawaK.IsSpecialVia`) when `K'` is special. -/
theorem isSpecialVia_gxIwasawaKOfFix (K' : (d.restrictFix x hx).GoodK L') (hK' : K'.IsSpecial)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hpar : ∀ P ∈ d.parabolics (d.extendFix hx L' rW rV).M,
      ∃ P' ∈ (d.restrictFix x hx).parabolics L'.M, P'.map (d.fixEmbed hx) ≤ P) :
    (gxIwasawaKOfFix K'.toIwasawaK hxss hpar).IsSpecialVia hx :=
  ⟨L', K', hK', map_fixEmbed_le_extendFix_M, le_rfl⟩

end Kx

end GGPData

end GSpinGGP
