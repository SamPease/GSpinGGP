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
weighted orbital integral of Beuzart-Plessis (Astérisque 418, §5.2) for the group `G_x` needs a
presentation of `M(y)`, the centralizer of `A_{G_y}`, as a Levi of `G`, and a maximal compact
subgroup `K_x` of `G_x(F)` (`ReducedLeviDatum.thetaGxBP`).  This file builds both from the
presentation `(L', K')` that `thetaF` uses for `G'_x` at `g'`:

* `L = extendFix L'` keeps the isotropic flags of `L'` (inside `W'_x`, `V'_x`) and puts the
  orthogonal complements `W''_x`, `V''_x` in weight `0`: the basis of `L'` is extended by a basis
  of the orthogonal complement of the image (`extBasis`, `IsWtGrading.extend`).  The weight-`0`
  spaces are the old ones plus `W''_x`, `V''_x`, so `L` is reduced as soon as `W''_x`, `V''_x` are
  not hyperbolic planes (`not_isHypPlane_extBW`, a Witt-index count).
* `fixEmbed(L'.M) ⊆ L.M`, `T_x × T_x ⊆ L.M` (the torus fixes `W'_x` pointwise) and
  `fixEmbed(A_{M'}) ⊆ A_M` (`fixEmbed_mem_AMF_extendFix`).
* `L.M = M(y)` (`isMx_extendFix`) when `L'.M = M'(g')`, the `sᵢ` are elliptic regular in
  `T_x`, `y` is regular in `G`, and `G_y(F)` is the image of the factor centralizers.
* `K_x = fixEmbed(K')` (`gxIwasawaKOfFix`) satisfies the Iwasawa decomposition on `G_x(F)` for
  the parabolics of `L.M` once each of them contains the image of a parabolic of `G'_x` with Levi
  `L'.M` (`hpar`); it is admissible in the sense of `GxIwasawaK.IsSpecialVia` by construction.

## Main definitions and results

* `extBasis`, `IsWtGrading.extend`: a weight grading extended by `0` along an isometric embedding.
* `CosetSpace.compactSpace_of_forall_eq_mul`: `ι(S)\Γ` is compact if a compact set meets every
  coset (and the converse `exists_isCompact_forall_eq_mul` for locally compact `Γ`).
* `GGPData.extendFix`: the extended reduced Levi datum.
* `GGPData.gxIwasawaKOfFix`, `GGPData.isSpecialVia_gxIwasawaKOfFix`: `K_x = fixEmbed(K')`.
* `GGPData.isMx_extendFix`: `L.M = M(y)` at `y = centProd (g', s₁, s₂)`.
* `GGPData.exists_isMx_isSpecialVia`: both, for the presentation `thetaPres` chooses at `g'`.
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
      rw [polar_eq_two_mul_bform, bform_map_orth j hu, mul_zero]]
    simp [ht0]

end GradingExtend

/-! ## 2. Compactness of `ι(S)\Γ` through compact sets meeting every coset -/

namespace CosetSpace

variable {S Γ : Type*} [Group S] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
variable (ι : S →* Γ)

open Pointwise in
/-- **`Γ → ι(S)\Γ` is open**: the saturation of an open `U` is `⋃ₛ ι(s) U`. -/
theorem isOpenMap_mk : IsOpenMap (mk ι) := by
  intro U hU
  change IsOpen (mk ι ⁻¹' (mk ι '' U))
  have : mk ι ⁻¹' (mk ι '' U) = ⋃ s : S, (fun g => ι s * g) '' U := by
    ext g
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu, he⟩
      obtain ⟨s, hs⟩ := (rel_iff ι u g).1 ((mk_eq_mk_iff ι u g).1 he)
      exact ⟨s, u, hu, hs.symm⟩
    · rintro ⟨s, u, hu, rfl⟩
      exact ⟨u, hu, (mk_eq_mk_iff ι _ _).2 ((rel_iff ι _ _).2 ⟨s, rfl⟩)⟩
  rw [this]
  exact isOpen_iUnion fun s => (Homeomorph.mulLeft (ι s)).isOpenMap U hU

/-- **A compact set meeting every coset**, for `ι(S)\Γ` compact and `Γ` locally compact. -/
theorem exists_isCompact_forall_eq_mul [LocallyCompactSpace Γ] [CompactSpace (CosetSpace ι)] :
    ∃ C : Set Γ, IsCompact C ∧ ∀ γ : Γ, ∃ s : S, ∃ c ∈ C, γ = ι s * c := by
  obtain ⟨C, hC, hcov⟩ := (isOpenMap_mk ι).exists_isCompact_subset_image isCompact_univ
    (fun q _ => ⟨out ι q, mk_out ι q⟩)
  refine ⟨C, hC, fun γ => ?_⟩
  obtain ⟨c, hc, he⟩ := hcov (Set.mem_univ (mk ι γ))
  obtain ⟨s, hs⟩ := (rel_iff ι c γ).1 ((mk_eq_mk_iff ι c γ).1 he)
  exact ⟨s, c, hc, hs⟩

omit [IsTopologicalGroup Γ] in
/-- **`ι(S)\Γ` is compact if a compact set meets every coset.** -/
theorem compactSpace_of_forall_eq_mul {C : Set Γ} (hC : IsCompact C)
    (h : ∀ γ : Γ, ∃ s : S, ∃ c ∈ C, γ = ι s * c) : CompactSpace (CosetSpace ι) := by
  refine ⟨?_⟩
  have : (Set.univ : Set (CosetSpace ι)) = mk ι '' C := by
    refine (Set.eq_univ_of_forall fun q => ?_).symm
    induction q using CosetSpace.ind with
    | h γ =>
      obtain ⟨s, c, hc, rfl⟩ := h γ
      exact ⟨c, hc, (mk_eq_mk_iff ι _ _).2 ((rel_iff ι _ _).2 ⟨s, rfl⟩)⟩
  rw [this]
  exact hC.image (continuous_mk ι)

end CosetSpace

namespace GGPData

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

/-! ## 5. Compactness of the centralizer at a read point -/

section ReadCompact

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- `T_x(F) ≃ txAmb` is inducing (both carry the topology of `C(W)^×`). -/
theorem isInducing_txAmbEquiv : Topology.IsInducing (d.txAmbEquiv x) := by
  have h : (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal :
      Topology.IsInducing fun t : ↥(d.torusOf x) => ((t : ↥(GSpin d.QW)) :
        (CliffordAlgebra d.QW)ˣ)) = _ := rfl
  have hc : (fun t : ↥(d.torusOf x) => ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)) =
      Subtype.val ∘ (d.txAmbEquiv x) := rfl
  exact (Topology.IsInducing.of_comp_iff Topology.IsInducing.subtypeVal).1
    (hc ▸ Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal)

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

variable (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **`L = extendFix L'` is `M(y)` at a read point** `y = centProd (g', s₁, s₂)` (`IsMx`), for
`L'` with `L'.M = M(g')` in `G'_x` and `s₁`, `s₂` elliptic regular in `T_x`, `y` regular in `G`,
given that `G_y(F)` is the image of `(G'_x)_{g'}(F) × (T_x)_{s₁}(F) × (T_x)_{s₂}(F)` (`hcent`).
`y ∈ L.M` (`centProd_mem_extendFix_M`); `G_y(F)` is compact modulo `A_M(F)`: a compact set meeting
every coset of `A_{M'}(F)` in `(G'_x)_{g'}(F)` (`IsMx` for `L'`) and of `F^×` in each
`(T_x)_{sᵢ}(F)` (`exists_isCompact_of_mem_txEllRegSet`) maps to one meeting every coset of
`A_M(F)`, since `fixEmbed(A_{M'}(F)) ⊆ A_M(F)` (`fixEmbed_mem_AMF_extendFix`) and the scalars of
`T_x × T_x` map to the central scalars of `G`. -/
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

/-- **A presentation of `M(y)` and a `K_x` at a read point** `y = centProd (g', s₁, s₂)`, built
from the special presentation `(L', K')` that `thetaF` uses for `G'_x` at `g'` (`thetaPres`):
`L = extendFix L'` (with `L.M = M(y)`, `isMx_extendFix`) and `K_x = fixEmbed(K')`
(`isSpecialVia_gxIwasawaKOfFix`).  The hypotheses are those of the two lemmas: `W''_x`, `V''_x`
are not hyperbolic planes, every parabolic of `G` with Levi `L.M` contains the image of one of
`G'_x` with Levi `L'.M` (`hpar`), `y` is regular in `G`, and `G_y(F)` is the image of the
product of the factor centralizers (`hcent`). -/
theorem exists_isMx_isSpecialVia
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW'' : ¬ IsHypPlane (d.QW.comp (rangeOrth (d.fixIsoW x)).subtype))
    (hV'' : ¬ IsHypPlane (d.QV.comp (rangeOrth (d.fixIsoV hx)).subtype))
    {g' : ↥(d.restrictFix x hx).G}
    (hg' : g' ∈ regularSet (d.restrictFix x hx).G (d.restrictFix x hx).lie)
    {p : Σ L' : (d.restrictFix x hx).ReducedLeviDatum,
      (d.restrictFix x hx).GoodK L'.toFlagLeviDatum}
    (hp : (d.restrictFix x hx).thetaPres ((d.restrictFix x hx).centG g') = some p)
    (hpar : ∀ rW rV, ∀ P ∈ d.parabolics (d.extendFix hx p.1.toFlagLeviDatum rW rV).M,
      ∃ P' ∈ (d.restrictFix x hx).parabolics p.1.M, P'.map (d.fixEmbed hx) ≤ P)
    {s₁ s₂ : ↥(d.torusOf x)} (hs₁ : s₁ ∈ d.txEllRegSet x) (hs₂ : s₂ ∈ d.txEllRegSet x)
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hcent : ∀ z ∈ d.centG (d.centProd hx (g', (s₁, s₂))),
      ∃ h ∈ (d.restrictFix x hx).centG g', ∃ t₁ t₂ : ↥(d.torusOf x),
        Commute t₁ s₁ ∧ Commute t₂ s₂ ∧ z = d.centProd hx (h, (t₁, t₂))) :
    ∃ (L : d.ReducedLeviDatum) (Kx : d.GxIwasawaK x L.M),
      L.IsMx (d.centProd hx (g', (s₁, s₂))) ∧ Kx.IsSpecialVia hx ∧
        p.1.M.map (d.fixEmbed hx) ≤ L.M ∧ Kx.K = p.2.K.map (d.fixEmbed hx) := by
  obtain ⟨hK', hMx⟩ := GGPData.thetaPres_spec hp
  have rW := d.not_isHypPlane_extBW hx p.1 hxss hW''
  have rV := d.not_isHypPlane_extBV hx p.1 hxss hV''
  exact ⟨d.extendFix hx p.1.toFlagLeviDatum rW rV,
    gxIwasawaKOfFix p.2.toIwasawaK hxss (hpar rW rV),
    isMx_extendFix hx (hMx g' hg' rfl) hs₁ hs₂ hyreg hcent,
    isSpecialVia_gxIwasawaKOfFix p.2 hK' hxss (hpar rW rV), map_fixEmbed_le_extendFix_M, rfl⟩

end ReadPres

end GGPData

end GSpinGGP
