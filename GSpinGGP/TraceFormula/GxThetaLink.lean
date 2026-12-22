/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GxThetaBP
import GSpinGGP.TraceFormula.GxThetaRead
import GSpinGGP.TraceFormula.GxParabolic
import GSpinGGP.GGP.LeviParabolics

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
* Every `P ∈ 𝒫(L.M)` contains `fixEmbed(P')` for the parabolic `P' ∈ 𝒫(L'.M)` of the flags
  `F_W ∩ W'_x`, `F_V ∩ V'_x` (`exists_mem_parabolics_map_fixEmbed_le`, `isLevi_gxFlag`).
* `G_y(F)` is the image of the factor centralizers when `y` is regular in `G`
  (`exists_centProd_eq_of_mem_centG`), so `L.M = M(y)` (`isMx_extendFix`) when `L'.M = M'(g')`
  and the `sᵢ` are elliptic regular in `T_x`.
* `K_x = fixEmbed(K')` (`gxIwasawaKOfFix`) satisfies the Iwasawa decomposition on `G_x(F)` for
  the parabolics of `L.M`; it is admissible in the sense of `GxIwasawaK.IsSpecialVia` by
  construction.
* When none of `W`, `V`, `W'_x`, `V'_x` is a hyperbolic plane, `a_G` agrees in
  `a_M = a_{M'}` (`extendFix_aG_eq`), giving `dim a_M^G = dim a_{M'}^{G'_x}`
  (`finrank_aMG_extendFix`) and an isomorphism `extendFix_aMGEquiv : a_{M'}^{G'_x} ≃ a_M^G`
  carrying `L'.latticeMG` onto `L.latticeMG` (`extendFix_latticeMG_eq_map`) and
  `proj_M^G(H_M(centProd (m', t)))` to `proj_{M'}^{G'_x}(H_{M'}(m'))`
  (`mkQ_HM_centProd_extendFix`). Every parabolic `P' ∈ 𝒫(L'.M)` lifts to some `P ∈ 𝒫(L.M)`
  (`exists_isLevi_extendFix_of_isLevi`, via `exists_isWtGrading_flagStab_eq_of_isLevi`), so the
  weights agree: `v^{G_x}_{M ∩ G_x}(centProd (h, t)) = v_{M'}(h)`
  (`vMGx_gxIwasawaKOfFix_centProd`).

## Main definitions and results

* `extBasis`, `IsWtGrading.extend`: a weight grading extended by `0` along an isometric embedding.
* `GGPData.not_isHypPlane_rangeOrth_fixIsoW`, `GGPData.not_isHypPlane_rangeOrth_fixIsoV`: `W''_x`,
  `V''_x` are not hyperbolic planes when `T_x(F)` has an elliptic regular element.
* `GGPData.extendFix`: the extended reduced Levi datum.
* `GGPData.isLevi_gxFlag`, `GGPData.exists_mem_parabolics_map_fixEmbed_le`,
  `GGPData.exists_isLevi_extendFix_of_isLevi`: the parabolic subgroups of `G` with Levi component
  `L.M` and those of `G'_x` with Levi component `L'.M`.
* `GGPData.exists_centProd_eq_of_mem_centG`: the centralizer of a point of `G_x` regular in `G`.
* `GGPData.gxIwasawaKOfFix`, `GGPData.isSpecialVia_gxIwasawaKOfFix`: `K_x = fixEmbed(K')`.
* `GGPData.isMx_extendFix`: `L.M = M(y)` at `y = centProd (g', s₁, s₂)`.
* `GGPData.isMx_extendFix_thetaPres`, `GGPData.isSpecialVia_gxIwasawaKOfFix_thetaPres`: both, for
  the presentation `thetaPres` chooses at `g'`; `GGPData.exists_isMx_isSpecialVia` packages them.
* `GGPData.extendFix_AMF_eq_map`, `GGPData.extendFix_aG_eq`, `GGPData.extendFix_aMGEquiv`,
  `GGPData.finrank_aMG_extendFix`, `GGPData.extendFix_latticeMG_eq_map`,
  `GGPData.vMGx_gxIwasawaKOfFix_centProd`: comparison of `A_M`, `a_M^G`, `latticeMG`, and `v_M`.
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
/-- **Converse of `map_mem_flagLevi_extBasis`**: `GSpin.map j g ∈ M(j(b) ∪ b^⊥, wt ∪ 0)` gives
`g ∈ M(b, wt)`, reading the coordinates of `P(GSpin.map j g) (j (b i)) = j (P(g) (b i))` on the
`j(b)` part. -/
theorem mem_flagLevi_of_map_mem_flagLevi_extBasis {g : GSpin Q₁}
    (hg : GSpin.map j hj g ∈ flagLevi (Q := Q₂) (extBasis j hj b) (Sum.elim wt 0)) :
    g ∈ flagLevi (Q := Q₁) b wt := by
  refine mem_flagLevi_iff.2 fun i k hk => ?_
  have := mem_flagLevi_iff.1 hg (Sum.inl i) (Sum.inl k) hk
  rwa [extBasis_inl, specP_map_apply, extBasis_repr_map_inl] at this

omit [Fintype ι] in
theorem map_mem_flagLevi_extBasis_iff {g : GSpin Q₁} :
    GSpin.map j hj g ∈ flagLevi (Q := Q₂) (extBasis j hj b) (Sum.elim wt 0) ↔
      g ∈ flagLevi (Q := Q₁) b wt :=
  ⟨mem_flagLevi_of_map_mem_flagLevi_extBasis j hj b, map_mem_flagLevi_extBasis j hj b⟩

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

omit [Fintype ι] in
/-- **The extended split centre is the image of `wtScalar` under `GSpin.map`**: an element of
`wtScalar` of `extBasis` fixes `j(V₁)^⊥` pointwise, so it lies in `range (GSpin.map j hj)`
(`mem_range_map_of_fixes_orth`). -/
theorem wtScalar_extBasis_eq_map (hQ₂ : IsNondeg Q₂) :
    wtScalar Q₂ (extBasis j hj b) (Sum.elim wt 0) =
      (wtScalar Q₁ b wt).map (GSpin.map j hj) := by
  apply le_antisymm
  · rintro g ⟨t, ht0, ht⟩
    have hfix : ∀ u, (∀ w, QuadraticMap.polar Q₂ (j w) u = 0) → specP Q₂ g u = u := by
      intro u hu
      have huR : u ∈ rangeOrth j := by
        refine LinearMap.BilinForm.mem_orthogonal_iff.2 ?_
        rintro _ ⟨w, rfl⟩
        have h2 := hu w
        rw [polar_eq_two_mul_bform] at h2
        exact (mul_eq_zero.1 h2).resolve_left (two_ne_zero' K)
      conv_lhs => rw [← (extBasis j hj b).linearCombination_repr u]
      conv_rhs => rw [← (extBasis j hj b).linearCombination_repr u]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rcases k with i | k
      · exact absurd (extBasis_repr_orth_inl j hj b huR i) (Finsupp.mem_support_iff.1 hk)
      · rw [map_smul, ht (Sum.inr k)]
        simp [ht0]
    obtain ⟨g', rfl⟩ := mem_range_map_of_fixes_orth hQ₂ j hj hfix
    refine ⟨g', ⟨t, ht0, fun i => ?_⟩, rfl⟩
    refine injective_of_isNondeg j hj ?_
    rw [← specP_map_apply j hj, ← extBasis_inl j hj b i, ht (Sum.inl i), map_smul, extBasis_inl]
    rfl
  · rintro _ ⟨g', hg', rfl⟩
    exact map_mem_wtScalar_extBasis j hj b hg'

omit [Fintype ι] in
/-- For nonzero weight `w`, the weight-`w` space of `extBasis` is the image of `wtSpan b wt w`. -/
theorem wtSpan_extBasis_of_ne_zero {w : ℤ} (hw : w ≠ 0) :
    wtSpan (extBasis j hj b) (Sum.elim wt 0) w = (wtSpan b wt w).map j.toLinearMap := by
  rw [wtSpan, wtSpan, Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i | k, hi, rfl⟩
    · exact ⟨b i, ⟨i, hi, rfl⟩, extBasis_inl j hj b i |>.symm⟩
    · exact absurd hi.symm hw
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨Sum.inl i, hi, extBasis_inl j hj b i⟩

omit [Fintype ι] in
/-- For nonzero weight `w`, the weight-`w` block determinant of `GSpin.map j hj g' * t` on
`extBasis` (with `t` fixing `j(V₁)` pointwise) equals the weight-`w` block determinant of `g'` on
`b`. -/
theorem det_wtBlock_extBasis_mul_eq {g' : GSpin Q₁} (hg' : g' ∈ flagLevi (Q := Q₁) b wt)
    {t : GSpin Q₂} (ht : ∀ v, specP Q₂ t (j v) = j v) {w : ℤ} (hw : w ≠ 0) :
    LinearMap.det (wtBlock (extBasis j hj b) (Sum.elim wt 0) w
        (specP Q₂ (GSpin.map j hj g' * t) : V₂ →ₗ[K] V₂)) =
      LinearMap.det (wtBlock b wt w (specP Q₁ g' : V₁ →ₗ[K] V₁)) := by
  classical
  have : Finite ι := Module.Finite.finite_basis b
  have : Fintype ι := Fintype.ofFinite ι
  have hgt : GSpin.map j hj g' * t ∈ flagLevi (Q := Q₂) (extBasis j hj b) (Sum.elim wt 0) :=
    Subgroup.mul_mem _ (map_mem_flagLevi_extBasis j hj b hg')
      (mem_flagLevi_extBasis_of_fix j hj b ht)
  rw [det_wtBlock_eq_det_toSquareBlockProp hgt w, det_wtBlock_eq_det_toSquareBlockProp hg' w]
  let e : {k : ι ⊕ Fin (finrank K (rangeOrth j)) // Sum.elim wt 0 k = w} ≃ {i : ι // wt i = w} :=
    { toFun := fun k => match k with
        | ⟨Sum.inl i, hi⟩ => ⟨i, hi⟩
        | ⟨Sum.inr _, hi⟩ => absurd hi.symm hw
      invFun := fun i => ⟨Sum.inl i.val, i.property⟩
      left_inv := fun k => by
        rcases k with ⟨i | k, hi⟩
        · rfl
        · exact absurd hi.symm hw
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlockProp,
    LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, e, Equiv.coe_fn_symm_mk]
  rw [extBasis_inl, specP_mul_apply, ht, specP_map_apply, extBasis_repr_map_inl]

/-- The flag of `hg.extend` is the image under `j` of the flag of `hg`. -/
theorem IsWtGrading.extend_flag_sub (hQ₁ : IsNondeg Q₁) (hQ₂ : IsNondeg Q₂)
    (hg : IsWtGrading Q₁ b wt n) (k : Fin (n + 1)) :
    ((hg.extend j hj b).flag hQ₂).sub k = ((hg.flag hQ₁).sub k).map j.toLinearMap := by
  have h1 := IsWtGrading.flag_sub hQ₂ (hg.extend j hj b) k
  have h2 := IsWtGrading.flag_sub hQ₁ hg k
  rw [h1, h2, Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  have hk : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.isLt
  constructor
  · rintro ⟨i | r, hi, rfl⟩
    · exact ⟨b i, ⟨i, hi, rfl⟩, (extBasis_inl j hj b i).symm⟩
    · simp only [Sum.elim_inr, Pi.zero_apply] at hi
      omega
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨Sum.inl i, hi, extBasis_inl j hj b i⟩

/-- `GSpin.map j hj` maps `flagStab (hg.flag hQ₁)` into `flagStab ((hg.extend j hj b).flag hQ₂)`. -/
theorem map_mem_flagStab_extend (hQ₁ : IsNondeg Q₁) (hQ₂ : IsNondeg Q₂)
    (hg : IsWtGrading Q₁ b wt n) {g' : GSpin Q₁} (hg' : g' ∈ flagStab (hg.flag hQ₁)) :
    GSpin.map j hj g' ∈ flagStab ((hg.extend j hj b).flag hQ₂) := by
  rw [mem_flagStab_iff]
  intro k v hv
  rw [hg.extend_flag_sub j hj b hQ₁ hQ₂ k] at hv ⊢
  obtain ⟨w, hw, rfl⟩ := hv
  exact ⟨specP Q₁ g' w, flagStab_mapsTo hg' k hw, (specP_map_apply j hj g' w).symm⟩

/-- `GSpin.map j hj` maps `flagUnip (hg.flag hQ₁)` into `flagUnip ((hg.extend j hj b).flag hQ₂)`. -/
theorem map_mem_flagUnip_extend (hQ₁ : IsNondeg Q₁) (hQ₂ : IsNondeg Q₂)
    (hg : IsWtGrading Q₁ b wt n) {u' : GSpin Q₁} (hu' : u' ∈ flagUnip (hg.flag hQ₁)) :
    GSpin.map j hj u' ∈ flagUnip ((hg.extend j hj b).flag hQ₂) := by
  refine ⟨map_mem_flagStab_extend j hj b hQ₁ hQ₂ hg hu'.1, fun k v hv => ?_, fun v hv => ?_, ?_⟩
  · rw [hg.extend_flag_sub j hj b hQ₁ hQ₂ k.succ] at hv
    rw [hg.extend_flag_sub j hj b hQ₁ hQ₂ k.castSucc]
    obtain ⟨w, hw, rfl⟩ := hv
    refine ⟨specP Q₁ u' w - w, hu'.2.1 k w hw, ?_⟩
    simp [specP_map_apply]
  · obtain ⟨w, r, rfl, hr⟩ := exists_orthogonal_decomp j hj v
    have hw : w ∈ (bform Q₁).orthogonal (hg.flag hQ₁).top := by
      intro t ht
      have hjt : j t ∈ ((hg.extend j hj b).flag hQ₂).top := by
        change j t ∈ ((hg.extend j hj b).flag hQ₂).sub (Fin.last n)
        rw [hg.extend_flag_sub j hj b hQ₁ hQ₂ (Fin.last n)]
        exact ⟨t, ht, rfl⟩
      have h0 := hv (j t) hjt
      rw [map_add, bform_isometry, show bform Q₂ (j t) r = 0 from by
        have hp := hr t
        rw [polar_eq_two_mul_bform] at hp
        exact (mul_eq_zero.1 hp).resolve_left (two_ne_zero' K), add_zero] at h0
      exact h0
    change specP Q₂ (GSpin.map j hj u') (j w + r) - (j w + r) ∈
      ((hg.extend j hj b).flag hQ₂).sub (Fin.last n)
    rw [hg.extend_flag_sub j hj b hQ₁ hQ₂ (Fin.last n)]
    refine ⟨specP Q₁ u' w - w, hu'.2.2.1 w hw, ?_⟩
    rw [map_add, specP_map_apply, specP_map_apply_of_orth j hj u' hr]
    change j (specP Q₁ u' w - w) = j (specP Q₁ u' w) + r - (j w + r)
    rw [map_sub]
    abel
  · have h := hu'.2.2.2.map (CliffordAlgebra.map j)
    simpa [GSpin.coe_map, map_sub, map_one] using h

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

/-- **`fixEmbed g' ∈ L.M` iff `g' ∈ L'.M`.** -/
theorem fixEmbed_mem_extendFix_M_iff {g' : ↥(d.restrictFix x hx).G} :
    d.fixEmbed hx g' ∈ (d.extendFix hx L' rW rV).M ↔ g' ∈ L'.M := by
  simp only [extendFix_M, GGPData.flagLeviG, Subgroup.mem_inf, Subgroup.mem_comap, fst_fixEmbed,
    snd_fixEmbed, map_mem_flagLevi_extBasis_iff]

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

/-! ## 4. The parabolic subgroups with Levi component `L.M` come from `G'_x` -/

section Parabolics

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
variable {L' : (d.restrictFix x hx).FlagLeviDatum}
  {rW : ¬ IsHypPlane (d.QW.comp (wtSpan (d.extBW hx L') (Sum.elim L'.wtW 0) 0).subtype)}
  {rV : ¬ IsHypPlane (d.QV.comp (wtSpan (d.extBV hx L') (Sum.elim L'.wtV 0) 0).subtype)}

/-- **`diag x ∈ L.M`** (`x ∈ T_x`). -/
theorem diag_mem_extendFix_M : d.diag x ∈ (d.extendFix hx L' rW rV).M :=
  pair_incl_mem_extendFix_M (d.self_mem_torusOf x) (d.self_mem_torusOf x)

variable (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))

include hxss in
/-- **The Levi decomposition of `P' = P_{F'_W} × P_{F'_V}` with Levi `L'.M`**, for `P = P_{F_W} ×
P_{F_V}` with Levi `L.M` and `F'_W = F_W ∩ W'_x`, `F'_V = F_V ∩ V'_x` (`gxFlagW'`, `gxFlagV'`):
for `p' ∈ P'`, `fixEmbed p' ∈ P` (`centProd_mem_whittB_iff`) is `m u` with `m ∈ L.M`, `u ∈ U`;
`diag x ∈ L.M` and the uniqueness of the decomposition (`L.M ∩ U = 1`) give that `m` and `u`
commute with `diag x`, so `m = centProd (m', t)` with `m' ∈ L'.M` (`fixEmbed_mem_extendFix_M_iff`)
and `u = centProd (u', s)` with `u' ∈ U'` (`exists_centProd_eq_of_mem_whittU`); the kernel of
`centProd` gives `p' = c m' u'` with `c` a central scalar. -/
theorem exists_mul_of_mem_whittB_gxFlag {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hL : d.IsLevi FW FV (d.extendFix hx L' rW rV).M) {p : ↥(d.restrictFix x hx).G}
    (hp : p ∈ (d.restrictFix x hx).whittB (d.gxFlagW' hx FW) (d.gxFlagV' hx FV)) :
    ∃ m ∈ L'.M, ∃ u ∈ (d.restrictFix x hx).whittU (d.gxFlagW' hx FW) (d.gxFlagV' hx FV),
      p = m * u := by
  set M := (d.extendFix hx L' rW rV).M
  set U := d.whittU FW FV
  set δ := d.diag x
  -- Step 1: `fixEmbed p ∈ P`, so `fixEmbed p = m u` with `m ∈ L.M`, `u ∈ U`.
  have hδ : δ ∈ M := diag_mem_extendFix_M
  have hP : δ ∈ d.whittB FW FV := hL.le hδ
  have hpP : d.fixEmbed hx p ∈ d.whittB FW FV := by
    rw [fixEmbed_eq_centProd]
    exact (centProd_mem_whittB_iff hxss hP (p, 1)).2 ⟨hp, one_mem _, one_mem _⟩
  obtain ⟨m, hm, u, hu, he⟩ := hL.exists_mul hpP
  -- Step 2: conjugating by `δ = diag x ∈ L.M` fixes `fixEmbed p` and preserves `L.M` and `U`;
  -- as `L.M ∩ U = 1`, it fixes `m`, so `m` and `u` lie in `G_x`.
  have hpδ : δ * d.fixEmbed hx p * δ⁻¹ = d.fixEmbed hx p := by
    rw [(d.fixEmbed_commute_diag hx p).symm.eq, mul_inv_cancel_right]
  have hu₂ : δ * u * δ⁻¹ ∈ U :=
    (Subgroup.normal_subgroupOf_iff (d.whittU_le_whittB FW FV)).1 (d.whittU_normal FW FV)
      u δ hu hP
  have hk : m⁻¹ * (δ * m * δ⁻¹) = u * (δ * u * δ⁻¹)⁻¹ := by
    have e : (δ * m * δ⁻¹) * (δ * u * δ⁻¹) = m * u := by
      rw [← he, ← hpδ, he]; group
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
  have hmk : m⁻¹ * (δ * m * δ⁻¹) ∈ M ⊓ U :=
    ⟨M.mul_mem (M.inv_mem hm) (M.mul_mem (M.mul_mem hδ hm) (M.inv_mem hδ)),
      hk ▸ U.mul_mem hu (U.inv_mem hu₂)⟩
  rw [hL.inf_eq_bot, Subgroup.mem_bot, inv_mul_eq_one] at hmk
  have hmx : m ∈ Subgroup.centralizer {δ} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc m * δ = (δ * m * δ⁻¹) * δ := by rw [← hmk]
      _ = δ * m := by group
  have hux : u ∈ Subgroup.centralizer {δ} := by
    have e : u = m⁻¹ * d.fixEmbed hx p := by rw [he, inv_mul_cancel_left]
    rw [e]
    refine mul_mem (inv_mem hmx) ?_
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (d.fixEmbed_commute_diag hx p).eq
  -- Step 3: `m = centProd (m', t)` with `m' ∈ L'.M`, and `u = centProd (u', s)` with `u' ∈ U'`.
  rw [← d.range_centProd hx hxss] at hmx
  obtain ⟨⟨m', t⟩, rfl⟩ := hmx
  have hm' : m' ∈ L'.M := by
    rw [← fixEmbed_mem_extendFix_M_iff (rW := rW) (rV := rV)]
    have e : d.fixEmbed hx m' = d.centProd hx (m', t) * (d.torusPairHom t)⁻¹ := by
      rw [centProd_apply, torusPairHom_apply, mul_inv_cancel_right]
    rw [e]
    exact M.mul_mem hm (M.inv_mem (pair_incl_mem_extendFix_M t.1.property t.2.property))
  obtain ⟨⟨u', s⟩, hu', -, -, rfl⟩ := exists_centProd_eq_of_mem_whittU (hx := hx) hxss hP hu hux
  -- Step 4: `(p, 1)` and `(m' u', t s)` differ by the kernel of `centProd`: `p = c m' u'` with
  -- `c` a central scalar pair, which lies in `L'.M`.
  have h1 : d.centProd hx ((p, 1) * ((m', t) * (u', s))⁻¹) = 1 := by
    rw [map_mul, map_inv, ← fixEmbed_eq_centProd, he, map_mul, mul_inv_cancel]
  obtain ⟨c₁, c₂, hc, -, -⟩ := (d.centProd_eq_one_iff hx _ _).1 h1
  simp only [Prod.fst_mul, Prod.fst_inv] at hc
  refine ⟨(d.restrictFix x hx).scalarPair c₁ c₂ * m', L'.M.mul_mem ?_ hm', u', hu', ?_⟩
  · refine ⟨Subgroup.mem_comap.2 ?_, Subgroup.mem_comap.2 ?_⟩
    · rw [GGPData.scalarPair, fst_pair]; exact scalarGSpin_mem_flagLevi L'.bW L'.wtW c₁
    · rw [GGPData.scalarPair, snd_pair]; exact scalarGSpin_mem_flagLevi L'.bV L'.wtV c₂
  · rw [← hc]; group

include hxss in
/-- **`P' = P_{F'_W} × P_{F'_V}` has Levi component `L'.M`** whenever `P = P_{F_W} × P_{F_V}` has
Levi component `L.M` (`L = extendFix L'`; `F'_W = F_W ∩ W'_x`, `F'_V = F_V ∩ V'_x`):
`L'.M ⊆ P'` as `fixEmbed(L'.M) ⊆ L.M ⊆ P`; `L'.M ∩ U' = 1` as `fixEmbed(L'.M ∩ U') ⊆ L.M ∩ U = 1`
and `centProd` is injective on the elements `(g', 1, 1)` (`eq_one_of_centProd_eq_one`);
`P' = L'.M U'` by `exists_mul_of_mem_whittB_gxFlag`. -/
theorem isLevi_gxFlag {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hL : d.IsLevi FW FV (d.extendFix hx L' rW rV).M) :
    (d.restrictFix x hx).IsLevi (d.gxFlagW' hx FW) (d.gxFlagV' hx FV) L'.M := by
  have hP : d.diag x ∈ d.whittB FW FV := hL.le diag_mem_extendFix_M
  have hle : L'.M ≤ (d.restrictFix x hx).whittB (d.gxFlagW' hx FW) (d.gxFlagV' hx FV) := by
    intro m hm
    have := hL.le (fixEmbed_mem_extendFix_M (rW := rW) (rV := rV) hm)
    rw [fixEmbed_eq_centProd] at this
    exact ((centProd_mem_whittB_iff hxss hP (m, 1)).1 this).1
  refine ⟨L'.isLevi.isClosed, hle, ?_⟩
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [Subgroup.disjoint_def]
    intro p hm hu
    rw [Subgroup.mem_subgroupOf] at hm hu
    have h1 : d.fixEmbed hx p ∈ (d.extendFix hx L' rW rV).M ⊓ d.whittU FW FV := by
      refine ⟨fixEmbed_mem_extendFix_M hm, ?_⟩
      rw [fixEmbed_eq_centProd]
      exact (centProd_one_mem_whittU_iff hxss hP _).2 hu
    rw [hL.inf_eq_bot, Subgroup.mem_bot, fixEmbed_eq_centProd] at h1
    have := eq_one_of_centProd_eq_one (Fl₁ := FW) (Fl₂ := FW) (one_mem _) (one_mem _) h1
    exact Subtype.ext (congrArg Prod.fst this)
  · refine Set.eq_univ_iff_forall.2 fun p => ?_
    obtain ⟨m, hm, u, hu, he⟩ := exists_mul_of_mem_whittB_gxFlag hxss hL p.property
    exact Set.mem_mul.2 ⟨⟨m, hle hm⟩, hm,
      ⟨u, (d.restrictFix x hx).whittU_le_whittB _ _ hu⟩, hu, Subtype.ext he.symm⟩

include hxss in
/-- **Every parabolic subgroup with Levi component `L.M` contains the image of one with Levi
component `L'.M`** (`L = extendFix L'`): for `P = P_{F_W} × P_{F_V} ∈ 𝒫(L.M)`, the parabolic
`P' = P_{F_W ∩ W'_x} × P_{F_V ∩ V'_x}` of `G'_x` lies in `𝒫(L'.M)` (`isLevi_gxFlag`) and
`fixEmbed(P') ⊆ P` (`centProd_mem_whittB_iff`, `diag x ∈ L.M ⊆ P`). -/
theorem exists_mem_parabolics_map_fixEmbed_le {P : Subgroup ↥d.G}
    (hP : P ∈ d.parabolics (d.extendFix hx L' rW rV).M) :
    ∃ P' ∈ (d.restrictFix x hx).parabolics L'.M, P'.map (d.fixEmbed hx) ≤ P := by
  obtain ⟨FW, FV, rfl, hL⟩ := hP
  have hP : d.diag x ∈ d.whittB FW FV := hL.le diag_mem_extendFix_M
  refine ⟨_, ⟨_, _, rfl, isLevi_gxFlag hxss hL⟩, ?_⟩
  rintro _ ⟨g', hg', rfl⟩
  rw [fixEmbed_eq_centProd]
  exact (centProd_mem_whittB_iff hxss hP (g', 1)).2 ⟨hg', one_mem _, one_mem _⟩

end Parabolics

/-! ## 5. `K_x = fixEmbed(K')` -/

section Kx

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
variable {L' : (d.restrictFix x hx).FlagLeviDatum}
  {rW : ¬ IsHypPlane (d.QW.comp (wtSpan (d.extBW hx L') (Sum.elim L'.wtW 0) 0).subtype)}
  {rV : ¬ IsHypPlane (d.QV.comp (wtSpan (d.extBV hx L') (Sum.elim L'.wtV 0) 0).subtype)}

/-- **`K_x = fixEmbed(K')` gives the Iwasawa decompositions of `G_x(F)`** for the parabolic
subgroups `P ∩ G_x`, `P ∈ 𝒫(L.M)`, `L = extendFix L'`: every such `P` contains `fixEmbed(P')` for
some `P' ∈ 𝒫(L'.M)` (`exists_mem_parabolics_map_fixEmbed_le`), `G_x(F) = fixEmbed(G'_x(F))
(T_x × T_x)(F)` (`range_centProd`), `G'_x(F) = P' K'`, and `T_x × T_x ⊆ L.M ⊆ P` commutes with
`fixEmbed`.  `K_x` is not a maximal compact subgroup of `G_x(F)` (it misses the compact part of
`T_x × T_x`); the Iwasawa decomposition puts the torus part in the parabolic factor. -/
def gxIwasawaKOfFix (K' : (d.restrictFix x hx).IwasawaK L')
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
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
    obtain ⟨P', hP', hle⟩ := exists_mem_parabolics_map_fixEmbed_le hxss hP
    obtain ⟨p', hp', k', hk', rfl⟩ := K'.mul_eq P' hP' h
    have hτ : d.pair ((t.1 : ↥(GSpin d.QW)), d.incl (t.2 : ↥(GSpin d.QW))) ∈ P := by
      obtain ⟨FW, FV, rfl, hL⟩ := hP
      exact hL.le (pair_incl_mem_extendFix_M t.1.property t.2.property)
    refine ⟨d.fixEmbed hx p' * d.pair ((t.1 : ↥(GSpin d.QW)), d.incl (t.2 : ↥(GSpin d.QW))),
      P.mul_mem (hle ⟨p', hp', rfl⟩) hτ, d.fixEmbed hx k', ⟨k', hk', rfl⟩, ?_⟩
    rw [centProd_apply, map_mul, mul_assoc, mul_assoc,
      (d.commute_fixEmbed_pair_incl hx k' t.1.property t.2.property).eq]

theorem gxIwasawaKOfFix_K (K' : (d.restrictFix x hx).IwasawaK L')
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (gxIwasawaKOfFix (rW := rW) (rV := rV) K' hxss).K = K'.K.map (d.fixEmbed hx) := rfl

/-- **`K_x = fixEmbed(K')` is admissible** (`GxIwasawaK.IsSpecialVia`) when `K'` is special. -/
theorem isSpecialVia_gxIwasawaKOfFix (K' : (d.restrictFix x hx).GoodK L') (hK' : K'.IsSpecial)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (gxIwasawaKOfFix (rW := rW) (rV := rV) K'.toIwasawaK hxss).IsSpecialVia hx :=
  ⟨L', K', hK', map_fixEmbed_le_extendFix_M, le_rfl⟩

end Kx

/-! ## 6. Compactness of the centralizer at a read point -/

section ReadCompact

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

variable (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
variable (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))

include hxss in
/-- **The centralizer of a regular read point is the image of the factor centralizers**: for
`y = centProd (g', s₁, s₂)` regular in `G`, every `z ∈ G_y(F)` is `centProd (h, t₁, t₂)` with
`h ∈ (G'_x)_{g'}(F)` and `tᵢ ∈ T_x(F)` commuting with `sᵢ`.  `G_y(F)` is commutative
(`commute_of_mem_centG`) and contains `diag x` (as `y ∈ G_x`), so `z ∈ G_x(F)`, the image of
`centProd` (`range_centProd`); `G_y(F)` also contains `centProd (g', 1, 1)` and
`centProd (1, s₁, s₂)`, and `z` commuting with each of them gives the componentwise commutation
(`commute_fst_of_commute_centProd`, `commute_snd_of_commute_centProd`).  In particular no element
of the centralizer conjugates `(g', s₁, s₂)` to a nontrivial central twist of itself. -/
theorem exists_centProd_eq_of_mem_centG {g' : ↥(d.restrictFix x hx).G}
    {s₁ s₂ : ↥(d.torusOf x)} (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    {z : ↥d.G} (hz : z ∈ d.centG (d.centProd hx (g', (s₁, s₂)))) :
    ∃ h ∈ (d.restrictFix x hx).centG g', ∃ t₁ t₂ : ↥(d.torusOf x),
      Commute t₁ s₁ ∧ Commute t₂ s₂ ∧ z = d.centProd hx (h, (t₁, t₂)) := by
  set y := d.centProd hx (g', (s₁, s₂))
  have hmem : ∀ r, Commute r (g', (s₁, s₂)) → d.centProd hx r ∈ d.centG y := fun r hr =>
    Subgroup.mem_centralizer_singleton_iff.2 (hr.map (d.centProd hx)).eq
  have hy : y ∈ Subgroup.centralizer {d.diag x} := by
    rw [← d.range_centProd hx hxss]; exact ⟨_, rfl⟩
  have hzx : z ∈ Subgroup.centralizer {d.diag x} := centG_le_centG_of_mem hyreg hy hz
  rw [← d.range_centProd hx hxss] at hzx
  obtain ⟨q, rfl⟩ := hzx
  have c₁ := commute_of_mem_centG hyreg hz (hmem (g', 1) (Prod.ext rfl (by simp)))
  have c₂ := commute_of_mem_centG hyreg hz (hmem (1, (s₁, s₂)) (Prod.ext (by simp) rfl))
  have e₁ := d.commute_fst_of_commute_centProd hx q g' c₁
  have e₂ := d.commute_snd_of_commute_centProd hx q (s₁, s₂) c₂
  refine ⟨q.1, Subgroup.mem_centralizer_singleton_iff.2 e₁, q.2.1, q.2.2, ?_, ?_, rfl⟩
  · exact Prod.ext_iff.1 e₂.eq |>.1
  · exact Prod.ext_iff.1 e₂.eq |>.2

include hxss in
/-- **`L = extendFix L'` is `M(y)` at a read point** `y = centProd (g', s₁, s₂)` (`IsMx`), for
`L'` with `L'.M = M(g')` in `G'_x`, `s₁`, `s₂` elliptic regular in `T_x` and `y` regular in `G`.
`y ∈ L.M` (`centProd_mem_extendFix_M`); `G_y(F)` is the image of `(G'_x)_{g'}(F) × (T_x)_{s₁}(F) ×
(T_x)_{s₂}(F)` (`exists_centProd_eq_of_mem_centG`), so it is compact modulo `A_M(F)`: a compact set
meeting every coset of `A_{M'}(F)` in `(G'_x)_{g'}(F)` (`IsMx` for `L'`) and of `F^×` in each
`(T_x)_{sᵢ}(F)` (`exists_isCompact_of_mem_txEllRegSet`) maps to one meeting every coset of
`A_M(F)`, since `fixEmbed(A_{M'}(F)) ⊆ A_M(F)` (`fixEmbed_mem_AMF_extendFix`) and the scalars of
`T_x × T_x` map to the central scalars of `G`.  `hyreg` is an assumption on the point: regularity
of `y` in `G` does not follow from that of `g'`, `s₁`, `s₂` in their factors (eigenvalues may
coincide across factors), and BP's `θ_f` is only read at regular points. -/
theorem isMx_extendFix {L' : (d.restrictFix x hx).ReducedLeviDatum}
    {rW : ¬ IsHypPlane (d.QW.comp
      (wtSpan (d.extBW hx L'.toFlagLeviDatum) (Sum.elim L'.wtW 0) 0).subtype)}
    {rV : ¬ IsHypPlane (d.QV.comp
      (wtSpan (d.extBV hx L'.toFlagLeviDatum) (Sum.elim L'.wtV 0) 0).subtype)}
    {g' : ↥(d.restrictFix x hx).G} (hL' : L'.IsMx g')
    {s₁ s₂ : ↥(d.torusOf x)} (hs₁ : s₁ ∈ d.txEllRegSet x) (hs₂ : s₂ ∈ d.txEllRegSet x)
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie) :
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
  obtain ⟨h, hh, t₁, t₂, ht₁, ht₂, hz⟩ := exists_centProd_eq_of_mem_centG hx hxss hyreg z.property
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

/-! ## 7. The presentation at a read point -/

section ReadPres

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **`extendFix` of the presentation of `G'_x` is `M(y)` at a read point**
`y = centProd (g', s₁, s₂)`: for the special presentation `p = (L', K')` that `thetaF` uses for
`G'_x` at `g'` (`thetaPres`), `L = extendFix L'` satisfies `IsMx y` (`isMx_extendFix`, with
`L'.M = M(g')` from `thetaPres_spec`).  The reducedness proofs `rW`, `rV` are arbitrary; they
exist when `s₁` is elliptic regular (`not_isHypPlane_extBW`, `not_isHypPlane_extBV`).
`hyreg` is as in `isMx_extendFix` (see there). -/
theorem isMx_extendFix_thetaPres
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G}
    (hg' : g' ∈ regularSet (d.restrictFix x hx).G (d.restrictFix x hx).lie)
    {p : Σ L' : (d.restrictFix x hx).ReducedLeviDatum,
      (d.restrictFix x hx).GoodK L'.toFlagLeviDatum}
    (hp : (d.restrictFix x hx).thetaPres ((d.restrictFix x hx).centG g') = some p)
    {rW : ¬ IsHypPlane (d.QW.comp
      (wtSpan (d.extBW hx p.1.toFlagLeviDatum) (Sum.elim p.1.wtW 0) 0).subtype)}
    {rV : ¬ IsHypPlane (d.QV.comp
      (wtSpan (d.extBV hx p.1.toFlagLeviDatum) (Sum.elim p.1.wtV 0) 0).subtype)}
    {s₁ s₂ : ↥(d.torusOf x)} (hs₁ : s₁ ∈ d.txEllRegSet x) (hs₂ : s₂ ∈ d.txEllRegSet x)
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie) :
    (d.extendFix hx p.1.toFlagLeviDatum rW rV).IsMx (d.centProd hx (g', (s₁, s₂))) :=
  isMx_extendFix hx hxss ((GGPData.thetaPres_spec hp).2 g' hg' rfl) hs₁ hs₂ hyreg

/-- **`fixEmbed` of the special compact subgroup of the presentation of `G'_x` is admissible**:
for the special presentation `p = (L', K')` that `thetaF` uses for `G'_x` at `g'` (`thetaPres`),
`K_x = gxIwasawaKOfFix K'` satisfies `IsSpecialVia` (`isSpecialVia_gxIwasawaKOfFix`, with `K'`
special from `thetaPres_spec`). -/
theorem isSpecialVia_gxIwasawaKOfFix_thetaPres {g' : ↥(d.restrictFix x hx).G}
    {p : Σ L' : (d.restrictFix x hx).ReducedLeviDatum,
      (d.restrictFix x hx).GoodK L'.toFlagLeviDatum}
    (hp : (d.restrictFix x hx).thetaPres ((d.restrictFix x hx).centG g') = some p)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {rW : ¬ IsHypPlane (d.QW.comp
      (wtSpan (d.extBW hx p.1.toFlagLeviDatum) (Sum.elim p.1.wtW 0) 0).subtype)}
    {rV : ¬ IsHypPlane (d.QV.comp
      (wtSpan (d.extBV hx p.1.toFlagLeviDatum) (Sum.elim p.1.wtV 0) 0).subtype)} :
    (gxIwasawaKOfFix (rW := rW) (rV := rV) p.2.toIwasawaK hxss).IsSpecialVia hx :=
  isSpecialVia_gxIwasawaKOfFix p.2 (GGPData.thetaPres_spec hp).1 hxss

/-- **Some presentation of `M(y)` and some admissible `K_x` exist at a read point**
`y = centProd (g', s₁, s₂)`: `extendFix L'` and `fixEmbed(K')` for the presentation `(L', K')` of
`G'_x` at `g'` (`isMx_extendFix_thetaPres`, `isSpecialVia_gxIwasawaKOfFix_thetaPres`), with
reducedness from `s₁ ∈ txEllRegSet x`.  This only shows that the quantifier `∀ L Kx` in
`bp_prop_5_7_1_diag` (i) is not vacuous at such points; the existential forgets the
construction, and statements about `L`, `Kx` use the two theorems above.  `hyreg` is an
assumption on the point (see `isMx_extendFix`). -/
theorem exists_isMx_isSpecialVia
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G}
    (hg' : g' ∈ regularSet (d.restrictFix x hx).G (d.restrictFix x hx).lie)
    {p : Σ L' : (d.restrictFix x hx).ReducedLeviDatum,
      (d.restrictFix x hx).GoodK L'.toFlagLeviDatum}
    (hp : (d.restrictFix x hx).thetaPres ((d.restrictFix x hx).centG g') = some p)
    {s₁ s₂ : ↥(d.torusOf x)} (hs₁ : s₁ ∈ d.txEllRegSet x) (hs₂ : s₂ ∈ d.txEllRegSet x)
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie) :
    ∃ (L : d.ReducedLeviDatum) (Kx : d.GxIwasawaK x L.M),
      L.IsMx (d.centProd hx (g', (s₁, s₂))) ∧ Kx.IsSpecialVia hx ∧
        p.1.M.map (d.fixEmbed hx) ≤ L.M ∧ Kx.K = p.2.K.map (d.fixEmbed hx) :=
  have rW := d.not_isHypPlane_extBW hx p.1 hxss ⟨s₁, hs₁⟩
  have rV := d.not_isHypPlane_extBV hx p.1 hxss ⟨s₁, hs₁⟩
  ⟨d.extendFix hx p.1.toFlagLeviDatum rW rV, gxIwasawaKOfFix p.2.toIwasawaK hxss,
    isMx_extendFix_thetaPres hx hxss hg' hp hs₁ hs₂ hyreg,
    isSpecialVia_gxIwasawaKOfFix_thetaPres hx hp hxss, map_fixEmbed_le_extendFix_M, rfl⟩

end ReadPres

/-! ## 8. Comparison of `a_M^G`, `latticeMG`, parabolics, and `v_M` for `extendFix` -/

section Weights

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
variable {L' : (d.restrictFix x hx).ReducedLeviDatum}
  {rW : ¬ IsHypPlane (d.QW.comp
    (wtSpan (d.extBW hx L'.toFlagLeviDatum) (Sum.elim L'.wtW 0) 0).subtype)}
  {rV : ¬ IsHypPlane (d.QV.comp
    (wtSpan (d.extBV hx L'.toFlagLeviDatum) (Sum.elim L'.wtV 0) 0).subtype)}

/-- **`A_M(F) = fixEmbed(A_{M'}(F))`** for the extended Levi datum (`wtScalar_extBasis_eq_map`). -/
theorem extendFix_AMF_eq_map :
    (d.extendFix hx L'.toFlagLeviDatum rW rV).AMF = L'.AMF.map (d.fixEmbed hx) := by
  apply le_antisymm
  · intro a ha
    rw [ReducedLeviDatum.mem_AMF_iff] at ha
    have hW : d.fst a ∈ wtScalar d.QW (extBasis (d.fixIsoW x) (d.restrictFix x hx).nondeg L'.bW)
        (Sum.elim L'.wtW 0) := ha.1
    have hV : d.snd a ∈ wtScalar d.QV (extBasis (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV L'.bV)
        (Sum.elim L'.wtV 0) := ha.2
    rw [wtScalar_extBasis_eq_map _ _ _ d.nondeg] at hW
    rw [wtScalar_extBasis_eq_map _ _ _ d.nondeg_QV] at hV
    obtain ⟨aW, haW, hfaW⟩ := hW
    obtain ⟨aV, haV, hfaV⟩ := hV
    refine ⟨(d.restrictFix x hx).pair (aW, aV),
      (ReducedLeviDatum.mem_AMF_iff _).2 ⟨by rw [fst_pair]; exact haW, by rw [snd_pair]; exact haV⟩,
      ?_⟩
    exact d.G_ext (by rw [fst_fixEmbed, fst_pair, hfaW]) (by rw [snd_fixEmbed, snd_pair, hfaV])
  · rintro _ ⟨a', ha', rfl⟩
    exact fixEmbed_mem_AMF_extendFix ha'

/-- **`a_G` agrees in `a_M = a_{M'}`** when none of `W`, `V`, `W'_x`, `V'_x` is a hyperbolic
plane (`mem_aG_iff`). -/
theorem extendFix_aG_eq (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) :
    (d.extendFix hx L'.toFlagLeviDatum rW rV).aG = L'.aG := by
  ext H
  refine Iff.trans (ReducedLeviDatum.mem_aG_iff _) (Iff.trans ?_ (L'.mem_aG_iff (H := H)).symm)
  refine forall_congr' fun c => ?_
  have hc : (d.extendFix hx L'.toFlagLeviDatum rW rV).IsCentralCoord c ↔ L'.IsCentralCoord c := by
    rcases c with (i | _) | (i | _)
    · exact iff_of_false hW hW'
    · exact Iff.rfl
    · exact iff_of_false hV hV'
    · exact Iff.rfl
  rw [hc]

/-- The canonical identification `L'.aMG ≃L[ℝ] (d.extendFix hx L' rW rV).aMG` induced by
`L.aG = L'.aG`. -/
def extendFix_aMGEquiv (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) :
    L'.aMG ≃L[ℝ] (d.extendFix hx L'.toFlagLeviDatum rW rV).aMG :=
  (Submodule.quotEquivOfEq L'.aG (d.extendFix hx L'.toFlagLeviDatum rW rV).aG
    (extendFix_aG_eq (rW := rW) (rV := rV) hW hV hW' hV').symm).toContinuousLinearEquiv

theorem extendFix_aMGEquiv_mkQ (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    (H : L'.aM) :
    extendFix_aMGEquiv (rW := rW) (rV := rV) hW hV hW' hV' (L'.aG.mkQ H) =
      (d.extendFix hx L'.toFlagLeviDatum rW rV).aG.mkQ H := rfl

/-- **`dim a_M^G = dim a_{M'}^{G'_x}`** (`extendFix_aMGEquiv`). -/
theorem finrank_aMG_extendFix (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) :
    finrank ℝ (d.extendFix hx L'.toFlagLeviDatum rW rV).aMG = finrank ℝ L'.aMG :=
  (extendFix_aMGEquiv (rW := rW) (rV := rV) hW hV hW' hV').toLinearEquiv.finrank_eq.symm

/-- The `W`-side `GL` coordinates of `H_M` on `centProd (m', t)` match those of `H_{M'}(m')`. -/
theorem HM_centProd_extendFix_inl_inl (m' : ↥L'.M) (t : ↥(d.torusOf x) × ↥(d.torusOf x))
    (i : Fin L'.FW.len) :
    (d.extendFix hx L'.toFlagLeviDatum rW rV).HM
        ⟨d.centProd hx (m', t), centProd_mem_extendFix_M m'.property t⟩ (Sum.inl (Sum.inl i)) =
      L'.HM m' (Sum.inl (Sum.inl i)) := by
  set L := d.extendFix hx L'.toFlagLeviDatum rW rV
  change Real.log ‖((wtDet (Q := d.QW) L.bW L.wtW ((i : ℤ) + 1)
      ⟨d.fst (d.centProd hx (m', t)), (centProd_mem_extendFix_M m'.property t).1⟩ : Fˣ) : F)‖ =
    Real.log ‖((wtDet (Q := (d.restrictFix x hx).QW) L'.bW L'.wtW ((i : ℤ) + 1)
      ⟨(d.restrictFix x hx).fst m', m'.property.1⟩ : Fˣ) : F)‖
  rw [wtDet_apply, wtDet_apply]
  congr 2
  change LinearMap.det (wtBlock (extBasis (d.fixIsoW x) (d.restrictFix x hx).nondeg L'.bW)
      (Sum.elim L'.wtW 0) ((i : ℤ) + 1)
      (specP d.QW (d.fst (d.centProd hx (m', t))) : (Fin d.m → F) →ₗ[F] (Fin d.m → F))) = _
  rw [fst_centProd]
  exact det_wtBlock_extBasis_mul_eq (d.fixIsoW x) (d.restrictFix x hx).nondeg L'.bW
    m'.property.1 (fun v => t.1.property.2 _ (d.fixIsoW_mem x v)) (by omega)

/-- The `V`-side `GL` coordinates of `H_M` on `centProd (m', t)` match those of `H_{M'}(m')`. -/
theorem HM_centProd_extendFix_inr_inl (m' : ↥L'.M) (t : ↥(d.torusOf x) × ↥(d.torusOf x))
    (i : Fin L'.FV.len) :
    (d.extendFix hx L'.toFlagLeviDatum rW rV).HM
        ⟨d.centProd hx (m', t), centProd_mem_extendFix_M m'.property t⟩ (Sum.inr (Sum.inl i)) =
      L'.HM m' (Sum.inr (Sum.inl i)) := by
  set L := d.extendFix hx L'.toFlagLeviDatum rW rV
  change Real.log ‖((wtDet (Q := d.QV) L.bV L.wtV ((i : ℤ) + 1)
      ⟨d.snd (d.centProd hx (m', t)), (centProd_mem_extendFix_M m'.property t).2⟩ : Fˣ) : F)‖ =
    Real.log ‖((wtDet (Q := (d.restrictFix x hx).QV) L'.bV L'.wtV ((i : ℤ) + 1)
      ⟨(d.restrictFix x hx).snd m', m'.property.2⟩ : Fˣ) : F)‖
  rw [wtDet_apply, wtDet_apply]
  congr 2
  change LinearMap.det (wtBlock (extBasis (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV L'.bV)
      (Sum.elim L'.wtV 0) ((i : ℤ) + 1)
      (specP d.QV (d.snd (d.centProd hx (m', t))) : d.V →ₗ[F] d.V)) = _
  rw [snd_centProd]
  refine det_wtBlock_extBasis_mul_eq (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV L'.bV
    m'.property.2 (fun v => ?_) (by omega)
  rw [fixIsoV_apply, specP_incl_apply, t.2.property.2 _ (d.fixIsoW_mem x v.1)]

/-- **`proj_M^G(H_M(centProd (m', t))) = proj_{M'}^{G'_x}(H_{M'}(m'))`** in `a_M^G ≃ a_{M'}^{G'_x}`:
the `GL` coordinates agree (`HM_centProd_extendFix_inl_inl`, `HM_centProd_extendFix_inr_inl`) and
the two `GSpin` coordinates lie in `a_G`. -/
theorem mkQ_HM_centProd_extendFix (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    (m' : ↥L'.M) (t : ↥(d.torusOf x) × ↥(d.torusOf x)) :
    (d.extendFix hx L'.toFlagLeviDatum rW rV).aG.mkQ
        ((d.extendFix hx L'.toFlagLeviDatum rW rV).HM
          ⟨d.centProd hx (m', t), centProd_mem_extendFix_M m'.property t⟩) =
      extendFix_aMGEquiv (rW := rW) (rV := rV) hW hV hW' hV' (L'.aG.mkQ (L'.HM m')) := by
  set L := d.extendFix hx L'.toFlagLeviDatum rW rV
  rw [extendFix_aMGEquiv_mkQ]
  refine (Submodule.Quotient.eq L.aG).2 ((L.mem_aG_iff (H := _)).2 fun c hc => ?_)
  change L.HM ⟨d.centProd hx (m', t), centProd_mem_extendFix_M m'.property t⟩ c - L'.HM m' c = 0
  rw [sub_eq_zero]
  rcases c with (i | _) | (i | _)
  · exact HM_centProd_extendFix_inl_inl m' t i
  · exact absurd trivial hc
  · exact HM_centProd_extendFix_inr_inl m' t i
  · exact absurd trivial hc

/-- **The lattice `proj_M^G(H_M(A_M(F)))` of `extendFix` is the image of `L'.latticeMG`** under
`extendFix_aMGEquiv` (`extendFix_AMF_eq_map`, `mkQ_HM_centProd_extendFix`). -/
theorem extendFix_latticeMG_eq_map (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) :
    (d.extendFix hx L'.toFlagLeviDatum rW rV).latticeMG =
      L'.latticeMG.map (extendFix_aMGEquiv (rW := rW) (rV := rV) hW hV hW' hV' :
        L'.aMG →+ (d.extendFix hx L'.toFlagLeviDatum rW rV).aMG) := by
  set L := d.extendFix hx L'.toFlagLeviDatum rW rV
  set e := extendFix_aMGEquiv (rW := rW) (rV := rV) hW hV hW' hV'
  rw [ReducedLeviDatum.latticeMG, ReducedLeviDatum.latticeMG, AddMonoidHom.map_closure]
  congr 1
  ext v
  constructor
  · rintro ⟨⟨m, hmA⟩, rfl⟩
    have hmA' : (m : ↥d.G) ∈ L'.AMF.map (d.fixEmbed hx) :=
      (extendFix_AMF_eq_map (rW := rW) (rV := rV)) ▸ hmA
    obtain ⟨a', ha', haeq⟩ := hmA'
    refine ⟨L'.aG.mkQ (L'.HM ⟨a', L'.AMF_le_M ha'⟩), ⟨⟨⟨a', L'.AMF_le_M ha'⟩, ha'⟩, rfl⟩, ?_⟩
    have hm_eq : m = ⟨d.centProd hx (a', 1), centProd_mem_extendFix_M (L'.AMF_le_M ha') 1⟩ :=
      Subtype.ext (by rw [← haeq, fixEmbed_eq_centProd])
    change e (L'.aG.mkQ (L'.HM ⟨a', L'.AMF_le_M ha'⟩)) = L.aG.mkQ (L.HM m)
    rw [hm_eq]
    exact (mkQ_HM_centProd_extendFix (rW := rW) (rV := rV) hW hV hW' hV'
      ⟨a', L'.AMF_le_M ha'⟩ 1).symm
  · rintro ⟨_, ⟨⟨m', hm'⟩, rfl⟩, rfl⟩
    refine ⟨⟨⟨d.centProd hx (m', 1), centProd_mem_extendFix_M m'.property 1⟩, ?_⟩, ?_⟩
    · change d.centProd hx (m', 1) ∈ L.AMF
      rw [← fixEmbed_eq_centProd]
      exact fixEmbed_mem_AMF_extendFix hm'
    · exact mkQ_HM_centProd_extendFix (rW := rW) (rV := rV) hW hV hW' hV' m' 1

/-- **Lifting a parabolic subgroup of `G'_x` with Levi `L'.M` to one of `G` with Levi `L.M`**:
given `(FW', FV')` with `d'.IsLevi FW' FV' L'.M`, classify `FW'` and `FV'` via
`exists_isWtGrading_flagStab_eq_of_isLevi` (refining any residual hyperbolic plane) and extend the
resulting gradings by weight `0` via `IsWtGrading.extend`. -/
theorem exists_isLevi_extendFix_of_isLevi {FW' : IsotropicFlag (d.restrictFix x hx).QW}
    {FV' : IsotropicFlag (d.restrictFix x hx).QV}
    (hL' : (d.restrictFix x hx).IsLevi FW' FV' L'.M) :
    ∃ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV),
      d.IsLevi FW FV (d.extendFix hx L'.toFlagLeviDatum rW rV).M ∧
      ((d.restrictFix x hx).whittB FW' FV').map (d.fixEmbed hx) ≤ d.whittB FW FV ∧
      ((d.restrictFix x hx).whittU FW' FV').map (d.fixEmbed hx) ≤ d.whittU FW FV := by
  let d' := d.restrictFix x hx
  let L := d.extendFix hx L'.toFlagLeviDatum rW rV
  have hτ : ∃ τ : F, τ ≠ 0 ∧ Function.Injective (fun k : ℤ => τ ^ k) := by
    obtain ⟨τ, hτ0, hτ1⟩ := NormedField.exists_norm_lt_one F
    refine ⟨τ, norm_pos_iff.1 hτ0, fun k₁ k₂ hk => ?_⟩
    dsimp only at hk
    have hnorm : ‖τ‖ ^ k₁ = ‖τ‖ ^ k₂ := by rw [← norm_zpow, ← norm_zpow, hk]
    exact (zpow_right_strictAnti₀ hτ0 hτ1).injective hnorm
  -- Extract factorwise `hle` and `hmul` on `W'_x` and `V'_x`.
  have hleW : flagLevi (Q := d'.QW) L'.bW L'.wtW ≤ flagStab FW' := fun m hm => by
    have hmM : d'.pair (m, 1) ∈ L'.M :=
      ⟨show d'.fst (d'.pair (m, 1)) ∈ flagLevi (Q := d'.QW) L'.bW L'.wtW by
          rw [fst_pair]; exact hm,
       show d'.snd (d'.pair (m, 1)) ∈ flagLevi (Q := d'.QV) L'.bV L'.wtV by
          rw [snd_pair]; exact (flagLevi L'.bV L'.wtV).one_mem⟩
    have h1 : d'.fst (d'.pair (m, 1)) ∈ flagStab FW' := (hL'.le hmM).1
    rw [fst_pair] at h1
    exact h1
  have hmulW : ∀ p ∈ flagStab FW', ∃ m ∈ flagLevi (Q := d'.QW) L'.bW L'.wtW,
      ∃ u ∈ flagUnip FW', p = m * u := fun p hp => by
    have hpB : d'.pair (p, 1) ∈ d'.whittB FW' FV' :=
      ⟨show d'.fst (d'.pair (p, 1)) ∈ flagStab FW' by rw [fst_pair]; exact hp,
       show d'.snd (d'.pair (p, 1)) ∈ flagStab FV' by
          rw [snd_pair]; exact (flagStab FV').one_mem⟩
    obtain ⟨m, hm, u, hu, hmu⟩ := hL'.exists_mul hpB
    have h1 := congrArg d'.fst hmu
    rw [fst_pair, map_mul] at h1
    exact ⟨d'.fst m, hm.1, d'.fst u, hu.1, h1⟩
  have hleV : flagLevi (Q := d'.QV) L'.bV L'.wtV ≤ flagStab FV' := fun m hm => by
    have hmM : d'.pair (1, m) ∈ L'.M :=
      ⟨show d'.fst (d'.pair (1, m)) ∈ flagLevi (Q := d'.QW) L'.bW L'.wtW by
          rw [fst_pair]; exact (flagLevi L'.bW L'.wtW).one_mem,
       show d'.snd (d'.pair (1, m)) ∈ flagLevi (Q := d'.QV) L'.bV L'.wtV by
          rw [snd_pair]; exact hm⟩
    have h1 : d'.snd (d'.pair (1, m)) ∈ flagStab FV' := (hL'.le hmM).2
    rw [snd_pair] at h1
    exact h1
  have hmulV : ∀ p ∈ flagStab FV', ∃ m ∈ flagLevi (Q := d'.QV) L'.bV L'.wtV,
      ∃ u ∈ flagUnip FV', p = m * u := fun p hp => by
    have hpB : d'.pair (1, p) ∈ d'.whittB FW' FV' :=
      ⟨show d'.fst (d'.pair (1, p)) ∈ flagStab FW' by
          rw [fst_pair]; exact (flagStab FW').one_mem,
       show d'.snd (d'.pair (1, p)) ∈ flagStab FV' by rw [snd_pair]; exact hp⟩
    obtain ⟨m, hm, u, hu, hmu⟩ := hL'.exists_mul hpB
    have h1 := congrArg d'.snd hmu
    rw [snd_pair, map_mul] at h1
    exact ⟨d'.snd m, hm.2, d'.snd u, hu.2, h1⟩
  obtain ⟨wtW', hgW', hW1, hW2, hW0, hWstab, hWunip⟩ :=
    exists_isWtGrading_flagStab_eq_of_isLevi d'.nondeg L'.hsW L'.reducedW hτ FW' hleW hmulW
  obtain ⟨wtV', hgV', hV1, hV2, hV0, hVstab, hVunip⟩ :=
    exists_isWtGrading_flagStab_eq_of_isLevi d'.nondeg_QV L'.hsV L'.reducedV hτ FV' hleV hmulV
  have hgW := hgW'.extend (d.fixIsoW x) d'.nondeg L'.bW
  have hgV := hgV'.extend (d.fixIsoV hx) d'.nondeg_QV L'.bV
  let FW := hgW.flag d.nondeg
  let FV := hgV.flag d.nondeg_QV
  -- The extended grading has the same weight spaces as `L`, hence the same Levi subgroup `L.M`.
  let Ltilde : d.FlagLeviDatum :=
    { FW := FW
      FV := FV
      ιW := _
      ιV := _
      bW := d.extBW hx L'.toFlagLeviDatum
      wtW := Sum.elim wtW' 0
      bV := d.extBV hx L'.toFlagLeviDatum
      wtV := Sum.elim wtV' 0
      hsW := hgW.isFlagSplitting_flag d.nondeg
      hsV := hgV.isFlagSplitting_flag d.nondeg_QV }
  have hM_eq : Ltilde.M = L.M := by
    have hspan : ∀ {V₁ V₂ : Type _} [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
        [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
        {Q₁ : QuadraticForm F V₁} {Q₂ : QuadraticForm F V₂}
        (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) {ι : Type _} [Fintype ι] (b : Basis ι F V₁)
        {wt₁ wt₂ : ι → ℤ}
        (h12 : ∀ u, ∃ u', wtSpan b wt₁ u = wtSpan b wt₂ u')
        (h21 : ∀ u', ∃ u, wtSpan b wt₂ u' = wtSpan b wt₁ u)
        (h00 : wtSpan b wt₂ 0 = wtSpan b wt₁ 0),
        flagLevi (Q := Q₂) (extBasis j hj b) (Sum.elim wt₂ 0) =
          flagLevi (Q := Q₂) (extBasis j hj b) (Sum.elim wt₁ 0) := by
      intro V₁ V₂ _ _ _ _ _ _ Q₁ Q₂ j hj ι _ b wt₁ wt₂ h12 h21 h00
      have h0ext : wtSpan (extBasis j hj b) (Sum.elim wt₂ 0) 0 =
          wtSpan (extBasis j hj b) (Sum.elim wt₁ 0) 0 := by
        rw [wtSpan_extBasis_zero, wtSpan_extBasis_zero, h00]
      refine flagLevi_eq_of_wtSpan_eq (fun u => ?_) (fun u' => ?_)
      · by_cases hu : u = 0
        · exact ⟨0, hu ▸ h0ext.symm⟩
        · obtain ⟨u', hu'⟩ := h12 u
          by_cases hu'0 : u' = 0
          · -- `wtSpan b wt₁ u = wtSpan b wt₂ 0 = wtSpan b wt₁ 0`; disjointness forces `⊥`
            have hbot : wtSpan b wt₁ u = ⊥ :=
              (disjoint_wtSpan hu).eq_bot_of_le (by rw [hu', hu'0, h00])
            -- Both weight spaces vanish; match with a weight `N` exceeding `max |wt₂|`.
            let N : ℤ := (Finset.univ.sup fun i => (wt₂ i).natAbs : ℕ) + 1
            refine ⟨N, ?_⟩
            rw [wtSpan_extBasis_of_ne_zero _ _ _ hu, hbot, Submodule.map_bot,
              wtSpan_extBasis_of_ne_zero _ _ _ (by omega)]
            have hN : wtSpan b wt₂ N = ⊥ := by
              rw [wtSpan, Submodule.span_eq_bot]
              rintro _ ⟨i, hi, rfl⟩
              have hle : (wt₂ i).natAbs ≤ Finset.univ.sup fun k => (wt₂ k).natAbs :=
                Finset.le_sup (f := fun k => (wt₂ k).natAbs) (Finset.mem_univ i)
              simp only [Set.mem_ofPred_eq] at hi
              omega
            rw [hN, Submodule.map_bot]
          · exact ⟨u', by rw [wtSpan_extBasis_of_ne_zero _ _ _ hu,
              wtSpan_extBasis_of_ne_zero _ _ _ hu'0, hu']⟩
      · by_cases hu' : u' = 0
        · exact ⟨0, hu' ▸ h0ext⟩
        · obtain ⟨u, hu⟩ := h21 u'
          by_cases hu0 : u = 0
          · have hbot : wtSpan b wt₂ u' = ⊥ :=
              (disjoint_wtSpan hu').eq_bot_of_le (by rw [hu, hu0, ← h00])
            let N : ℤ := (Finset.univ.sup fun i => (wt₁ i).natAbs : ℕ) + 1
            refine ⟨N, ?_⟩
            rw [wtSpan_extBasis_of_ne_zero _ _ _ hu', hbot, Submodule.map_bot,
              wtSpan_extBasis_of_ne_zero _ _ _ (by omega)]
            have hN : wtSpan b wt₁ N = ⊥ := by
              rw [wtSpan, Submodule.span_eq_bot]
              rintro _ ⟨i, hi, rfl⟩
              have hle : (wt₁ i).natAbs ≤ Finset.univ.sup fun k => (wt₁ k).natAbs :=
                Finset.le_sup (f := fun k => (wt₁ k).natAbs) (Finset.mem_univ i)
              simp only [Set.mem_ofPred_eq] at hi
              omega
            rw [hN, Submodule.map_bot]
          · exact ⟨u, by rw [wtSpan_extBasis_of_ne_zero _ _ _ hu',
              wtSpan_extBasis_of_ne_zero _ _ _ hu0, hu]⟩
    change d.flagLeviG _ _ _ _ = d.flagLeviG _ _ _ _
    unfold GGPData.flagLeviG
    rw [hspan (d.fixIsoW x) d'.nondeg L'.bW hW1 hW2 hW0,
      hspan (d.fixIsoV hx) d'.nondeg_QV L'.bV hV1 hV2 hV0]
    rfl
  refine ⟨FW, FV, hM_eq ▸ Ltilde.isLevi, ?_, ?_⟩
  · rintro _ ⟨g', hg', rfl⟩
    refine ⟨?_, ?_⟩
    · change d.fst (d.fixEmbed hx g') ∈ flagStab FW
      rw [fst_fixEmbed]
      exact map_mem_flagStab_extend (d.fixIsoW x) d'.nondeg L'.bW d'.nondeg d.nondeg hgW'
        (hWstab.symm ▸ hg'.1)
    · change d.snd (d.fixEmbed hx g') ∈ flagStab FV
      rw [snd_fixEmbed]
      exact map_mem_flagStab_extend (d.fixIsoV hx) d'.nondeg_QV L'.bV d'.nondeg_QV d.nondeg_QV hgV'
        (hVstab.symm ▸ hg'.2)
  · rintro _ ⟨u', hu', rfl⟩
    refine ⟨?_, ?_⟩
    · change d.fst (d.fixEmbed hx u') ∈ flagUnip FW
      rw [fst_fixEmbed]
      exact map_mem_flagUnip_extend (d.fixIsoW x) d'.nondeg L'.bW d'.nondeg d.nondeg hgW'
        (hWunip.symm ▸ hu'.1)
    · change d.snd (d.fixEmbed hx u') ∈ flagUnip FV
      rw [snd_fixEmbed]
      exact map_mem_flagUnip_extend (d.fixIsoV hx) d'.nondeg_QV L'.bV d'.nondeg_QV d.nondeg_QV hgV'
        (hVunip.symm ▸ hu'.2)

/-- `H_{P ∩ G_x}(m u k) = H_M(m)` for any flags `(FW, FV)` defining `P ∈ 𝒫(L.M)`. -/
theorem hParGx_mul_of_flags {L : d.ReducedLeviDatum} (Kx : d.GxIwasawaK x L.M)
    (P : ↥(d.parabolics L.M)) {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (hP : (P : Subgroup ↥d.G) = d.whittB FW FV) (hL : d.IsLevi FW FV L.M)
    (m : ↥L.M) {u k : ↥d.G} (hu : u ∈ d.whittU FW FV) (hk : k ∈ Kx.K) :
    L.hParGx Kx P ((m : ↥d.G) * u * k) = L.HM m := by
  have hB : d.whittB P.property.choose P.property.choose_spec.choose = d.whittB FW FV :=
    P.property.choose_spec.choose_spec.1.symm.trans hP
  have hmu : (m : ↥d.G) * u ∈ d.whittB FW FV :=
    (d.whittB FW FV).mul_mem (hL.le m.property) (d.whittU_le_whittB FW FV hu)
  have hmu0 : (m : ↥d.G) * u ∈ d.whittB P.property.choose P.property.choose_spec.choose := hB ▸ hmu
  rw [show (m : ↥d.G) * u * k =
      ((⟨(m : ↥d.G) * u, hmu0⟩ :
        ↥(d.whittB P.property.choose P.property.choose_spec.choose)) : ↥d.G) * k
      from rfl,
    L.hParGx_mul Kx P ⟨(m : ↥d.G) * u, hmu0⟩ hk,
    L.HM_proj_congr P.property.choose_spec.choose_spec.2 hL hB ((m : ↥d.G) * u) hmu0,
    hL.proj_mul m hu]

/-- **Comparison of weights `v^{G_x}_{M ∩ G_x}(centProd (h, t)) = v_{M'}(h)`**: the points
`proj_M^G(H_{P ∩ G_x}(centProd (h, t)))` for `P ∈ 𝒫(L.M)` are carried onto the points
`proj_{M'}^{G'_x}(H_{P'}(h))` for `P' ∈ 𝒫(L'.M)` by `extendFix_aMGEquiv` (`isLevi_gxFlag` for
`⊆`, `exists_isLevi_extendFix_of_isLevi` for `⊇`), which also carries `L'.latticeMG` onto
`L.latticeMG` (`extendFix_latticeMG_eq_map`); `Measure.hullVolume_map` concludes. -/
theorem vMGx_gxIwasawaKOfFix_centProd (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV)
    (K' : (d.restrictFix x hx).IwasawaK L'.toFlagLeviDatum)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (h : ↥(d.restrictFix x hx).G) (t : ↥(d.torusOf x) × ↥(d.torusOf x)) :
    (d.extendFix hx L'.toFlagLeviDatum rW rV).vMGx
        (gxIwasawaKOfFix (rW := rW) (rV := rV) K' hxss) (d.centProd hx (h, t)) =
      L'.vM K' h := by
  let d' := d.restrictFix x hx
  let L := d.extendFix hx L'.toFlagLeviDatum rW rV
  let Kx := gxIwasawaKOfFix (rW := rW) (rV := rV) K' hxss
  let e := extendFix_aMGEquiv (rW := rW) (rV := rV) hW hV hW' hV'
  -- Step 1: lifting an Iwasawa decomposition `h = m' u' k'` in `G'_x` to `centProd (h, t)`.
  have hsplit : ∀ (m' u' k' : ↥d'.G), h = m' * u' * k' →
      d.centProd hx (h, t) =
        d.centProd hx (m', t) * d.fixEmbed hx u' * d.fixEmbed hx k' := fun m' u' k' he => by
    rw [he, centProd_apply, centProd_apply, map_mul, map_mul, mul_assoc, mul_assoc]
    have hc1 := (d.commute_fixEmbed_pair_incl hx u' t.1.property t.2.property).eq
    have hc2 := (d.commute_fixEmbed_pair_incl hx k' t.1.property t.2.property).eq
    calc d.fixEmbed hx m' * (d.fixEmbed hx u' *
          (d.fixEmbed hx k' * d.pair ((t.1 : ↥(GSpin d.QW)), d.incl (t.2 : ↥(GSpin d.QW)))))
        = d.fixEmbed hx m' * (d.fixEmbed hx u' *
          (d.pair ((t.1 : ↥(GSpin d.QW)), d.incl (t.2 : ↥(GSpin d.QW))) * d.fixEmbed hx k')) := by
          rw [hc2]
      _ = d.fixEmbed hx m' *
          ((d.fixEmbed hx u' * d.pair ((t.1 : ↥(GSpin d.QW)), d.incl (t.2 : ↥(GSpin d.QW)))) *
            d.fixEmbed hx k') := by rw [mul_assoc]
      _ = d.fixEmbed hx m' *
          ((d.pair ((t.1 : ↥(GSpin d.QW)), d.incl (t.2 : ↥(GSpin d.QW))) * d.fixEmbed hx u') *
            d.fixEmbed hx k') := by rw [hc1]
      _ = _ := by simp only [mul_assoc]
  -- Step 2: `extendFix_aMGEquiv` carries the `H_{P'}(h)` set onto the `H_{P ∩ G_x}` set.
  have hS :
      (Set.range fun P : ↥(d.parabolics L.M) =>
          L.aG.mkQ (L.hParGx Kx P (d.centProd hx (h, t)))) =
        e '' Set.range fun P' : ↥(d'.parabolics L'.M) => L'.aG.mkQ (L'.hPar K' P' h) := by
    ext v
    constructor
    · -- Direction `⊆`: intersect `P ∈ 𝒫(L.M)` with `G'_x` (`isLevi_gxFlag`).
      rintro ⟨P, rfl⟩
      set FW := P.property.choose
      set FV := P.property.choose_spec.choose
      have hPeq : (P : Subgroup ↥d.G) = d.whittB FW FV := P.property.choose_spec.choose_spec.1
      have hL : d.IsLevi FW FV L.M := P.property.choose_spec.choose_spec.2
      have hL' : d'.IsLevi (d.gxFlagW' hx FW) (d.gxFlagV' hx FV) L'.M := isLevi_gxFlag hxss hL
      have hP' : d'.whittB (d.gxFlagW' hx FW) (d.gxFlagV' hx FV) ∈ d'.parabolics L'.M :=
        ⟨_, _, rfl, hL'⟩
      obtain ⟨p', hp', k', hk', hh⟩ := K'.mul_eq _ hP' h
      obtain ⟨m', hm', u', hu', hp'eq⟩ := hL'.exists_mul hp'
      have hheq : h = m' * u' * k' := by rw [hh, hp'eq]
      have hu : d.fixEmbed hx u' ∈ d.whittU FW FV := by
        rw [fixEmbed_eq_centProd]
        exact (centProd_one_mem_whittU_iff hxss (hL.le diag_mem_extendFix_M) u').2 hu'
      have hk : d.fixEmbed hx k' ∈ Kx.K := ⟨k', hk', rfl⟩
      have hvalL : L.hParGx Kx P (d.centProd hx (h, t)) =
          L.HM ⟨d.centProd hx (m', t), centProd_mem_extendFix_M hm' t⟩ := by
        rw [hsplit m' u' k' hheq]
        exact hParGx_mul_of_flags Kx P hPeq hL
          ⟨d.centProd hx (m', t), centProd_mem_extendFix_M hm' t⟩ hu hk
      have hvalL' : L'.hPar K' ⟨_, hP'⟩ h = L'.HM ⟨m', hm'⟩ := by
        rw [L'.hPar_eq K' ⟨_, hP'⟩ rfl hL', hheq]
        exact L'.hP_mul hL' K'.isCompact _ ⟨m', hm'⟩ hu' hk'
      refine ⟨L'.aG.mkQ (L'.hPar K' ⟨_, hP'⟩ h), ⟨⟨_, hP'⟩, rfl⟩, ?_⟩
      dsimp only
      rw [hvalL, hvalL']
      exact (mkQ_HM_centProd_extendFix (rW := rW) (rV := rV) hW hV hW' hV' ⟨m', hm'⟩ t).symm
    · -- Direction `⊇`: lift `P' ∈ 𝒫(L'.M)` via `exists_isLevi_extendFix_of_isLevi`.
      rintro ⟨_, ⟨P', rfl⟩, rfl⟩
      set FW' := P'.property.choose
      set FV' := P'.property.choose_spec.choose
      have hP'eq : (P' : Subgroup ↥d'.G) = d'.whittB FW' FV' :=
        P'.property.choose_spec.choose_spec.1
      have hL' : d'.IsLevi FW' FV' L'.M := P'.property.choose_spec.choose_spec.2
      obtain ⟨FW, FV, hL, -, hUle⟩ :=
        exists_isLevi_extendFix_of_isLevi (rW := rW) (rV := rV) hL'
      have hP : d.whittB FW FV ∈ d.parabolics L.M := ⟨FW, FV, rfl, hL⟩
      obtain ⟨p', hp', k', hk', hh⟩ := K'.mul_eq P' P'.property h
      obtain ⟨m', hm', u', hu', hp'eq⟩ := hL'.exists_mul (hP'eq ▸ hp')
      have hheq : h = m' * u' * k' := by rw [hh, hp'eq]
      have hu : d.fixEmbed hx u' ∈ d.whittU FW FV := hUle ⟨u', hu', rfl⟩
      have hk : d.fixEmbed hx k' ∈ Kx.K := ⟨k', hk', rfl⟩
      have hvalL : L.hParGx Kx ⟨_, hP⟩ (d.centProd hx (h, t)) =
          L.HM ⟨d.centProd hx (m', t), centProd_mem_extendFix_M hm' t⟩ := by
        rw [hsplit m' u' k' hheq]
        exact hParGx_mul_of_flags Kx ⟨_, hP⟩ rfl hL
          ⟨d.centProd hx (m', t), centProd_mem_extendFix_M hm' t⟩ hu hk
      have hvalL' : L'.hPar K' P' h = L'.HM ⟨m', hm'⟩ := by
        rw [L'.hPar_eq K' P' hP'eq hL', hheq]
        exact L'.hP_mul hL' K'.isCompact _ ⟨m', hm'⟩ hu' hk'
      refine ⟨⟨_, hP⟩, ?_⟩
      dsimp only
      rw [hvalL, hvalL']
      exact mkQ_HM_centProd_extendFix (rW := rW) (rV := rV) hW hV hW' hV' ⟨m', hm'⟩ t
  -- Step 3: apply `Measure.hullVolume_map` using `extendFix_latticeMG_eq_map`.
  obtain ⟨D, hD, -⟩ := L.exists_isAddFundamentalDomain_latticeHaar_eq_one
  have hcount : Countable ↥(L.latticeMG.toIntSubmodule) := by
    obtain ⟨h1, h2⟩ := L.latticeMG_isLattice
    have : IsZLattice ℝ L.latticeMG.toIntSubmodule := ⟨h2⟩
    infer_instance
  simp only [ReducedLeviDatum.vMGx, ReducedLeviDatum.vM]
  rw [hS]
  have hlat := extendFix_latticeMG_eq_map (rW := rW) (rV := rV) hW hV hW' hV'
  have : Countable ↥(L'.latticeMG.map (e : L'.aMG →+ L.aMG)) := by rw [← hlat]; exact hcount
  rw [hlat] at hD
  rw [hlat]
  exact MeasureTheory.Measure.hullVolume_map e hD _

end Weights

end GGPData

end GSpinGGP
