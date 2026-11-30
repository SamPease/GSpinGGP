/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.WtSpan
import GSpinGGP.GGP.Descent
import GSpinGGP.Foundations.Misc
import GSpinGGP.Literature.GSpin

/-!
# The Levi quotient as `C · GSpin(W̃)`

Ingredients for the decomposition of the Levi `M = P/U` of a flag stabilizer as `C · ι(G̃(F))`, with `C`
commuting with the image `ι(G̃(F))` of the `GSpin` factor (Thesis §9.3; the abstract isomorphism
`M ≅ ∏ GL × GSpin` is M. Asgari, *Local L-functions for split spinor groups*, Canad. J. Math. 54
(2002), 673–693, §2).

## Main results

* `GSpin.commute_map_of_specP_eq`: an element of `GSpin(V₂)` acting trivially on `f(V₁)` commutes with
  `GSpin.map f (GSpin(V₁))` (exactly, in `GSpin(V₂)`).
* `det_wtBlock_zero_eq_one`: for `g` in the Levi `M_F` of a flag splitting, the weight-zero block of
  `P(g)` has determinant one.
* `exists_flagSplitting_wtSpan_zero`: a flag splitting with a prescribed weight-zero space.
* `exists_mul_map_mul_of_mem_flagStab`: every element of a flag stabilizer is `c · GSpin.map j h · u`
  with `c` acting trivially on the image of `j` and `u` unipotent.
* `GGPData.IsLeviEmbedding.exists_commute_mul`: for a Levi embedding `ι`, every element of `M = P/U`
  is `c · ι(g)` with `c` commuting with `ι(G̃(F))`.
-/

namespace GSpinGGP

open CliffordAlgebra

section Commute

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
  [AddCommGroup V₂] [Module K V₂] {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}

/-- An element of `GSpin(V₂)` fixing `f(V₁)` pointwise commutes with `GSpin.map f (GSpin(V₁))`. -/
theorem GSpin.commute_map_of_specP_eq (f : Q₁ →qᵢ Q₂) (hf : IsNondeg Q₁) {g : GSpin Q₂}
    (hg : ∀ w, specP Q₂ g (f w) = f w) (h : GSpin Q₁) : Commute g (GSpin.map f hf h) := by
  have hι : ∀ w, Commute ((g : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂)
      (CliffordAlgebra.map f (ι Q₁ w)) := fun w => by
    rw [CliffordAlgebra.map_apply_ι]
    have h1 := mul_ι_eq_ι_specP_mul g (f w)
    rw [LinearEquiv.coe_coe, hg w] at h1
    exact h1
  have hc := commute_algHom_of_commute_ι (CliffordAlgebra.map f) hι
    (((h : GSpin Q₁) : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁)
  apply Subtype.ext
  apply Units.ext
  simpa [Commute, SemiconjBy, GSpin.coe_map] using hc

end Commute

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

section Splitting

universe u

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {Q : QuadraticForm K V}

open Module

/-- **A flag splitting with prescribed weight-zero space**: for a nondegenerate subspace `Wt`
orthogonal to the top `Z` of the flag, of dimension `dim V − 2 dim Z`, there is a splitting `(b, wt)`
of the flag whose weight-zero span is `Wt`.  The proof is that of `exists_flagSplitting`, with the
dual vectors `f_i` of the basis of `Z` chosen in `Wtᗮ`; then the complement `X = (Z + span f)ᗮ`
contains `Wt` and has its dimension. -/
theorem exists_flagSplitting_wtSpan_zero (hQ : IsNondeg Q) (F : IsotropicFlag Q)
    (Wt : Submodule K V) (horth : ∀ w ∈ Wt, ∀ z ∈ F.top, bform Q w z = 0)
    (hnd : ∀ w ∈ Wt, (∀ w' ∈ Wt, bform Q w w' = 0) → w = 0)
    (hdim : finrank K Wt + 2 * finrank K F.top = finrank K V) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (b : Basis ι K V) (wt : ι → ℤ),
      IsFlagSplitting F b wt ∧ wtSpan b wt 0 = Wt := by
  classical
  set Z := F.top with hZdef
  have hZiso : IsTotallyIsotropic Q Z := F.isotropic _
  have hBZ : ∀ {x y : V}, x ∈ Z → y ∈ Z → bform Q x y = 0 := fun hx hy =>
    bform_eq_zero_of_isTotallyIsotropic hZiso hx hy
  have hsymm : ∀ x y : V, bform Q x y = bform Q y x := bform_comm Q
  -- an adapted basis of `Z`
  let Vf : ℤ → Submodule K Z := fun w => (flagWt F w).comap Z.subtype
  obtain ⟨s, e, wtE, he, hcoordE⟩ := exists_adapted_basis (Vf := Vf)
    (fun a b' h => Submodule.comap_mono (F.flagWt_anti h)) (F.len + 1)
    (by
      simp only [Vf]
      rw [F.flagWt_eq_top (by push_cast; omega), Submodule.comap_top])
    (by
      simp only [Vf]
      rw [F.flagWt_eq_bot (by push_cast; omega), Submodule.comap_bot, Submodule.ker_subtype])
  have : Fintype s := FiniteDimensional.fintypeBasisIndex e
  have he' : ∀ i, ((e i : Z) : V) ∈ flagWt F (wtE i) := he
  have hcoordV : ∀ i a, wtE i < a → ∀ z : Z, (z : V) ∈ flagWt F a → e.coord i z = 0 :=
    fun i a ha z hz => hcoordE i a ha z hz
  have hwt1 : ∀ i, 1 ≤ wtE i := by
    intro i
    by_contra h
    have h0 := hcoordV i 1 (by omega) (e i) (by rw [F.flagWt_one]; exact (e i).2)
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same] at h0
    exact one_ne_zero h0
  -- `z = ∑ coord_l(z) e_l` in `V`
  have hZsum : ∀ z : Z, (z : V) = ∑ l, e.coord l z • ((e l : Z) : V) := by
    intro z
    have h := congrArg Subtype.val (e.sum_repr z)
    rw [Submodule.coe_sum] at h
    simp only [Submodule.coe_smul] at h
    simp only [Basis.coord_apply]
    exact h.symm
  -- dual vectors
  have hZW : ∀ {z : V}, z ∈ Z → z ∈ Wt → z = 0 := fun hz hw =>
    hnd _ hw fun w' hw' => by rw [hsymm]; exact horth w' hw' _ hz
  -- extend `coord_i` from `Z` by zero on `Wt`, through `V ⧸ Wt`
  have hinj : Function.Injective (Wt.mkQ ∘ₗ Z.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    exact Subtype.ext (hZW z.2 hz)
  have hext : ∀ i, ∃ φ : V →ₗ[K] K, φ ∘ₗ Z.subtype = e.coord i ∧ ∀ w ∈ Wt, φ w = 0 := fun i => by
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
      ((e.coord i) ∘ₗ (LinearEquiv.ofInjective _ hinj).symm.toLinearMap)
    refine ⟨ψ ∘ₗ Wt.mkQ, ?_, fun w hw => ?_⟩
    · ext z
      have := congr($hψ ⟨_, LinearMap.mem_range_self _ z⟩)
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply]
      convert this using 2
      simp only [LinearEquiv.coe_coe]
      rw [eq_comm, LinearEquiv.symm_apply_eq]
      rfl
    · rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hw,
        map_zero]
  choose φ hφ hφW using hext
  let f' : s → V := fun i => ((bform Q).toDual hQ).symm (φ i)
  have hf'z : ∀ i (z : Z), bform Q (f' i) z = e.coord i z := by
    intro i z
    exact (LinearMap.BilinForm.apply_toDual_symm_apply (hB := hQ) _ _).trans congr($(hφ i) z)
  have hf'W : ∀ i, ∀ w ∈ Wt, bform Q (f' i) w = 0 := fun i w hw =>
    (LinearMap.BilinForm.apply_toDual_symm_apply (hB := hQ) _ _).trans (hφW i w hw)
  let f : s → V := fun i => f' i - (⅟2 : K) • ∑ l, bform Q (f' l) (f' i) • ((e l : Z) : V)
  have hfz : ∀ i (z : Z), bform Q (f i) z = e.coord i z := by
    intro i z
    simp only [f, map_sub, map_smul, map_sum, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, hBZ (e _).2 z.2, smul_zero, Finset.sum_const_zero,
      sub_zero, hf'z]
  have hcoord_e : ∀ i l, e.coord i (e l) = if l = i then 1 else 0 := by
    intro i l
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  have hfe : ∀ i l, bform Q (f i) (e l) = if l = i then 1 else 0 := fun i l => by
    rw [hfz, hcoord_e]
  have hff : ∀ i j, bform Q (f i) (f j) = 0 := by
    intro i j
    have h1 : ∀ x : V, bform Q (f i) x = bform Q (f' i) x -
        (⅟2 : K) * ∑ l, bform Q (f' l) (f' i) * bform Q (e l) x := by
      intro x
      simp only [f, map_sub, map_smul, map_sum, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, smul_eq_mul]
    have h2 : ∀ l, bform Q (e l) (f j) = if l = j then 1 else 0 := fun l => by
      rw [hsymm, hfe]
    have h3 : bform Q (f' i) (f j) = bform Q (f' i) (f' j) -
        (⅟2 : K) * bform Q (f' j) (f' i) := by
      have : bform Q (f' i) (f j) = bform Q (f' i) (f' j) -
          (⅟2 : K) * ∑ l, bform Q (f' l) (f' j) * bform Q (f' i) (e l) := by
        simp only [f, map_sub, map_smul, map_sum, smul_eq_mul]
      rw [this]
      simp only [hf'z, hcoord_e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      rw [hsymm (f' i) (f' j)]
    rw [h1, h3]
    simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsymm (f' j) (f' i)]
    have : (⅟2 : K) + ⅟2 = 1 := by rw [← two_mul, mul_invOf_self]
    linear_combination (-(bform Q (f' i) (f' j))) * this
  -- the complement `X`
  let πX : V →ₗ[K] (s → K) × (s → K) :=
    LinearMap.prod (LinearMap.pi fun i => bform Q (e i)) (LinearMap.pi fun i => bform Q (f i))
  let X := LinearMap.ker πX
  have hX : ∀ {x : V}, x ∈ X ↔ (∀ i, bform Q (e i) x = 0) ∧ ∀ i, bform Q (f i) x = 0 := by
    intro x
    simp [X, πX, Prod.ext_iff, funext_iff]
  have hXZ : ∀ {x : V}, x ∈ X → ∀ z : Z, bform Q z x = 0 := by
    intro x hx z
    rw [hZsum z]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      (hX.1 hx).1, smul_zero, Finset.sum_const_zero]
  let bX := Module.finBasis K X
  -- the family
  let c : s ⊕ s ⊕ Fin (finrank K X) → V := fun x => match x with
    | Sum.inl i => e i
    | Sum.inr (Sum.inl i) => f i
    | Sum.inr (Sum.inr k) => bX k
  have hef : ∀ i j, bform Q (e i) (f j) = if i = j then 1 else 0 := fun i j => by
    rw [hsymm, hfe]
  have hli : LinearIndependent K c := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hpair : ∀ y : V, ∑ x, g x * bform Q y (c x) = 0 := by
      intro y
      have := congrArg (bform Q y) hg
      simpa [map_sum, map_smul] using this
    have hA : ∀ j, g (Sum.inr (Sum.inl j)) = 0 := by
      intro j
      have h := hpair (e j)
      simp only [Fintype.sum_sum_type, c, hBZ (e j).2 (e _).2, hef, (hX.1 (bX _).2).1, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at h
      exact h
    have hB : ∀ j, g (Sum.inl j) = 0 := by
      intro j
      have h := hpair (f j)
      simp only [Fintype.sum_sum_type, c, hfe, hff, (hX.1 (bX _).2).2, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at h
      exact h
    have hC : ∀ k, g (Sum.inr (Sum.inr k)) = 0 := by
      have h0 : ∑ k, g (Sum.inr (Sum.inr k)) • ((bX k : X) : V) = 0 := by
        simpa [Fintype.sum_sum_type, c, hA, hB] using hg
      have h1 : ∑ k, g (Sum.inr (Sum.inr k)) • bX k = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum] using h0
      exact (Fintype.linearIndependent_iff.1 bX.linearIndependent) _ h1
    rintro (j | j | k)
    exacts [hB j, hA j, hC k]
  -- decomposition
  have hproj : ∀ v : V, v - ∑ i, bform Q (f i) v • ((e i : Z) : V) -
      ∑ i, bform Q (e i) v • f i ∈ X := by
    intro v
    rw [hX]
    constructor
    · intro j
      simp only [map_sub, map_sum, map_smul, smul_eq_mul, hBZ (e j).2 (e _).2, mul_zero,
        Finset.sum_const_zero, sub_zero, hef, mul_ite, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, sub_self]
    · intro j
      simp only [map_sub, map_sum, map_smul, smul_eq_mul, hfe, hff, mul_zero,
        Finset.sum_const_zero, sub_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, sub_self]
  have hsp : ⊤ ≤ Submodule.span K (Set.range c) := by
    intro v _
    have hx := hproj v
    have hv : v = ∑ i, bform Q (f i) v • c (Sum.inl i) + ∑ i, bform Q (e i) v • c (Sum.inr
        (Sum.inl i)) + ((⟨_, hx⟩ : X) : V) := by
      simp only [c]; abel
    rw [hv]
    refine add_mem (add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨Sum.inl i, rfl⟩)) (sum_mem fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩))) ?_
    have : ((⟨_, hx⟩ : X) : V) = ∑ k, bX.repr ⟨_, hx⟩ k • c (Sum.inr (Sum.inr k)) := by
      have h := congrArg Subtype.val (bX.sum_repr ⟨_, hx⟩)
      rw [Submodule.coe_sum] at h
      simp only [Submodule.coe_smul] at h
      exact h.symm
    rw [this]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr k), rfl⟩)
  let b := Basis.mk hli hsp
  have hb : ∀ x, b x = c x := fun x => Basis.mk_apply hli hsp x
  let wt : s ⊕ s ⊕ Fin (finrank K X) → ℤ := fun x => match x with
    | Sum.inl i => wtE i
    | Sum.inr (Sum.inl i) => -wtE i
    | Sum.inr (Sum.inr _) => 0
  -- coefficients
  have hpairb : ∀ (y v : V), bform Q y v = ∑ x, b.repr v x * bform Q y (c x) := by
    intro y v
    conv_lhs => rw [← b.sum_repr v]
    simp [map_sum, map_smul, hb]
  have hrepr_f : ∀ v i, b.repr v (Sum.inr (Sum.inl i)) = bform Q (e i) v := by
    intro v i
    rw [hpairb]
    simp only [Fintype.sum_sum_type, c, hBZ (e i).2 (e _).2, hef, (hX.1 (bX _).2).1, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hrepr_e : ∀ v i, b.repr v (Sum.inl i) = bform Q (f i) v := by
    intro v i
    rw [hpairb]
    simp only [Fintype.sum_sum_type, c, hfe, hff, (hX.1 (bX _).2).2, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hrepr_Z : ∀ (z : Z) k, b.repr z (Sum.inr (Sum.inr k)) = 0 := by
    intro z k
    rw [hZsum z]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    have : ((e l : Z) : V) = b (Sum.inl l) := (hb (Sum.inl l)).symm
    rw [this, b.repr_self, Finsupp.single_apply, ite_eq_right (by simp), smul_zero]
  have hle_Z : ∀ {w : ℤ}, 1 ≤ w → ∀ {v : V}, v ∈ flagWt F w → v ∈ Z := by
    intro w hw v hv
    show v ∈ F.top
    rw [← F.flagWt_one]; exact F.flagWt_anti hw hv
  have hfW : ∀ i, ∀ w ∈ Wt, bform Q (f i) w = 0 := fun i w hw => by
    simp only [f, map_sub, map_smul, map_sum, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, hf'W i w hw, smul_eq_mul]
    simp [hsymm _ w, horth w hw _ (e _).2]
  have hWX : Wt ≤ X := fun w hw =>
    hX.2 ⟨fun i => by rw [hsymm]; exact horth w hw _ (e i).2, fun i => hfW i w hw⟩
  have hcard : Fintype.card s = finrank K Z := (finrank_eq_card_basis e).symm
  have hdimV : 2 * Fintype.card s + finrank K X = finrank K V := by
    rw [finrank_eq_card_basis b]
    simp [Fintype.card_sum]
    omega
  have hXW : X = Wt := (Submodule.eq_of_le_of_finrank_eq hWX (by omega)).symm
  have hwt0 : wtSpan b wt 0 = X := by
    apply le_antisymm
    · rw [wtSpan, Submodule.span_le]
      rintro _ ⟨(i | i | k), hi, rfl⟩
      · exact absurd hi (by have := hwt1 i; simp [wt]; omega)
      · exact absurd hi (by have := hwt1 i; simp [wt]; omega)
      · rw [hb]; exact (bX k).2
    · intro x hx
      have h := congrArg Subtype.val (bX.sum_repr ⟨x, hx⟩)
      rw [Submodule.coe_sum] at h
      simp only [Submodule.coe_smul] at h
      rw [← h]
      refine sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (Sum.inr k),
        rfl, by rw [hb]⟩)
  refine ⟨_, inferInstance, inferInstance, b, wt, ⟨?_, ?_, ?_, ?_⟩, hwt0.trans hXW⟩
  · rintro (i | i | k) <;> rw [hb]
    · exact he' i
    · show f i ∈ flagWt F (-wtE i)
      rw [F.flagWt_neg_eq_orthogonal (by have := hwt1 i; omega)]
      intro y hy
      rw [hsymm, hfz i ⟨y, hle_Z (by have := hwt1 i; omega) hy⟩]
      exact hcoordV i _ (by omega) _ hy
    · show (bX k : V) ∈ flagWt F 0
      rw [F.flagWt_zero]
      intro y hy
      exact hXZ (bX k).2 ⟨y, hy⟩
  · intro w v hv
    rintro (i | i | k) hi
    · have hi : wtE i < w := hi
      rw [hrepr_e, hfz i ⟨v, hle_Z (by have := hwt1 i; omega) hv⟩]
      exact hcoordV i w hi _ hv
    · have hi : -wtE i < w := hi
      rw [hrepr_f]
      exact F.bform_flagWt (by omega) (he' i) hv
    · have hi : (0 : ℤ) < w := hi
      exact hrepr_Z ⟨v, hle_Z (by omega) hv⟩ k
  · rintro (i | i | k) (j | j | l) hij <;> rw [hb, hb]
    · exact hBZ (e i).2 (e j).2
    · show bform Q (e i) (f j) = 0
      rw [hef, ite_eq_right]
      rintro rfl; exact hij (by simp [wt])
    · exact (hX.1 (bX l).2).1 i
    · show bform Q (f i) (e j) = 0
      rw [hfe, ite_eq_right]
      rintro rfl; exact hij (by simp [wt])
    · exact hff i j
    · exact (hX.1 (bX l).2).2 i
    · show bform Q (bX k) (e j) = 0
      rw [hsymm]; exact (hX.1 (bX k).2).1 j
    · show bform Q (bX k) (f j) = 0
      rw [hsymm]; exact (hX.1 (bX k).2).2 j
    · exact absurd (by simp [wt]) hij
  · simp [wt, Fintype.sum_sum_type]

end Splitting

section OneFactor

open Module

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {V' : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
variable {Q : QuadraticForm K V} {Q' : QuadraticForm K V'}

omit [FiniteDimensional K V] [FiniteDimensional K V'] in
/-- An isometric embedding of a nondegenerate quadratic space is injective (any field with `2`
invertible). -/
theorem injective_of_isNondeg (j : Q' →qᵢ Q) (hQ' : IsNondeg Q') : Function.Injective j := by
  intro x y hxy
  rw [← sub_eq_zero]
  apply hQ'.1
  intro z
  rw [← bform_isometry j, map_sub, hxy, sub_self]; simp

omit [FiniteDimensional K V] [FiniteDimensional K V'] in
/-- A flag splitting whose weight-zero space is the image of an isometric embedding `j` of a
nondegenerate space orthogonal to the top of the flag, of complementary dimension
(`exists_flagSplitting_wtSpan_zero`). -/
theorem exists_flagSplitting_wtSpan_zero_range {V : Type u} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} (hQ : IsNondeg Q)
    (hQ' : IsNondeg Q') (F : IsotropicFlag Q) (j : Q' →qᵢ Q)
    (horth : ∀ x, ∀ z ∈ F.top, QuadraticMap.polar Q (j x) z = 0)
    (hdim : finrank K V' + 2 * finrank K F.top = finrank K V) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (b : Basis ι K V) (wt : ι → ℤ),
      IsFlagSplitting F b wt ∧ wtSpan b wt 0 = LinearMap.range j.toLinearMap := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero' K
  have hQ'n : ∀ x, (∀ y, bform Q' x y = 0) → x = 0 := fun x hx => hQ'.1 x hx
  refine exists_flagSplitting_wtSpan_zero hQ F _ ?_ ?_ ?_
  · rintro _ ⟨x, rfl⟩ z hz
    have := horth x z hz
    rw [polar_eq_two_mul_bform] at this
    exact (mul_eq_zero.1 this).resolve_left h2
  · rintro _ ⟨x, rfl⟩ hx
    have : x = 0 := hQ'n x fun y => by
      rw [← bform_isometry j]; exact hx _ ⟨y, rfl⟩
    simp [this]
  · rw [LinearMap.finrank_range_of_inj (injective_of_isNondeg j hQ')]; exact hdim

/-- **One factor of the Levi decomposition.**  Let `j : Q' → Q` be an isometric embedding whose
image `W̃` is orthogonal to the top `Z` of the flag and has dimension `dim V − 2 dim Z`.  Every `p` in
the flag stabilizer is `c · GSpin.map j h · u` with `c` in the stabilizer acting trivially on `W̃`,
`h ∈ GSpin(Q')` and `u` in the unipotent radical.  Proof: take a splitting with weight-zero space
`W̃` (`exists_flagSplitting_wtSpan_zero`) and the Levi decomposition `p = m u`; the block of `P(m)` on
`W̃` has determinant one (`det_wtBlock_zero_eq_one`), so, transported by `j`, it is `P(h)` for some
`h ∈ GSpin(Q')` (`gspin_specP_surjective_SO`); put `c = m · GSpin.map j h⁻¹`. -/
theorem exists_mul_map_mul_of_mem_flagStab (hQ : IsNondeg Q) (hQ' : IsNondeg Q')
    (F : IsotropicFlag Q) (j : Q' →qᵢ Q)
    (horth : ∀ x, ∀ z ∈ F.top, QuadraticMap.polar Q (j x) z = 0)
    (hdim : finrank K V' + 2 * finrank K F.top = finrank K V) {p : GSpin Q}
    (hp : p ∈ flagStab F) :
    ∃ c ∈ flagStab F, ∃ h : GSpin Q', ∃ u ∈ flagUnip F,
      p = c * GSpin.map j hQ' h * u ∧ ∀ w, specP Q c (j w) = j w := by
  classical
  have h2 : (2 : K) ≠ 0 := two_ne_zero' K
  have hsymm : ∀ x y : V, bform Q x y = bform Q y x := bform_comm Q
  have hQ'n : ∀ x, (∀ y, bform Q' x y = 0) → x = 0 := fun x hx => hQ'.1 x hx
  set Wt := LinearMap.range j.toLinearMap with hWt
  have hjinj : Function.Injective j := injective_of_isNondeg j hQ'
  obtain ⟨ι, _, _, b, wt, hs, hW0⟩ :=
    exists_flagSplitting_wtSpan_zero_range hQ hQ' F j horth hdim
  obtain ⟨m, hm, u, hu, rfl⟩ := hs.exists_mem_flagLevi_mul hQ hp
  set A : V →ₗ[K] V := (specP Q m : V →ₗ[K] V) with hA
  have hmemW : ∀ {v}, v ∈ Wt ↔ wtProj b wt 0 v = v := fun {v} => by
    rw [hWt, ← hW0, ← isHomog_iff_mem_wtSpan, isHomog_iff_wtProj]
  have hAW : ∀ v ∈ Wt, A v ∈ Wt := fun v hv => by
    rw [hmemW] at hv ⊢
    have := congr($(hm 0) v)
    simp only [LinearMap.comp_apply] at this
    rw [← this, hv]
  -- `det (A|_{W̃}) = 1`
  have hdetW : LinearMap.det (A.restrict hAW) = 1 := by
    set M := wtBlock b wt 0 A with hMd
    have hMdef : ∀ v, M v = wtProj b wt 0 (A v) + (v - wtProj b wt 0 v) := fun v => rfl
    let pr : V →ₗ[K] Wt := (wtProj b wt 0).codRestrict Wt fun v => by
      rw [hmemW]; exact congr($(wtProj_comp_self (b := b) (wt := wt) 0) v)
    have hcompl : IsCompl Wt (LinearMap.ker pr) :=
      LinearMap.isCompl_of_proj (f := pr) fun x => Subtype.ext (hmemW.1 x.2)
    have hMW : ∀ v ∈ Wt, M v ∈ Wt := fun v hv => by
      have hv' := hmemW.1 hv
      rw [hMdef, hv', sub_self, add_zero]
      exact hmemW.2 (by rw [← LinearMap.comp_apply, wtProj_comp_self (b := b) (wt := wt)])
    have hMR : ∀ v ∈ LinearMap.ker pr, M v ∈ LinearMap.ker pr := fun v hv => by
      have hv' : wtProj b wt 0 v = 0 := congrArg Subtype.val hv
      have hAv : wtProj b wt 0 (A v) = 0 := by
        have := congr($(hm 0) v)
        simp only [LinearMap.comp_apply] at this
        rw [← hA] at this
        rw [← this, hv', map_zero]
      have : M v = v := by rw [hMdef, hAv, hv', zero_add, sub_zero]
      rw [this]; exact hv
    have h1 := det_eq_det_restrict_mul_det_restrict hcompl hMW hMR
    have hRid : M.restrict hMR = LinearMap.id := by
      ext ⟨v, hv⟩
      have hv' : wtProj b wt 0 v = 0 := congrArg Subtype.val hv
      have hAv : wtProj b wt 0 (A v) = 0 := by
        have := congr($(hm 0) v)
        simp only [LinearMap.comp_apply] at this
        rw [← hA] at this
        rw [← this, hv', map_zero]
      change M v = v
      rw [hMdef, hAv, hv', zero_add, sub_zero]
    have hWeq : M.restrict hMW = A.restrict hAW := by
      ext ⟨v, hv⟩
      have hv' := hmemW.1 hv
      change M v = A v
      rw [hMdef, hv', sub_self, add_zero]
      exact hmemW.1 (hAW v hv)
    rw [hRid, LinearMap.det_id, mul_one, hWeq, det_wtBlock_zero_eq_one hQ hs hm] at h1
    exact h1.symm
  -- the block of `A` on `W̃`, transported to `V'`
  let e : V' ≃ₗ[K] Wt := LinearEquiv.ofInjective j.toLinearMap hjinj
  have he : ∀ x, (e x : V) = j x := fun x => rfl
  let g₀ : V' →ₗ[K] V' := e.symm.toLinearMap ∘ₗ A.restrict hAW ∘ₗ e.toLinearMap
  have hg₀ : ∀ x, j (g₀ x) = A (j x) := fun x => by
    rw [← he]; simp [g₀]; rfl
  have hg₀inj : Function.Injective g₀ := fun x y hxy => by
    apply hjinj
    apply (specP Q m).injective
    change A (j x) = A (j y)
    rw [← hg₀, ← hg₀, hxy]
  let g : V' ≃ₗ[K] V' := LinearMap.linearEquivOfInjective g₀ hg₀inj rfl
  have hgdet : LinearMap.det (g : V' →ₗ[K] V') = 1 := by
    change LinearMap.det g₀ = 1
    have := LinearMap.det_conj (A.restrict hAW) e.symm
    rw [← hdetW, ← this]
    rfl
  have hgiso : ∀ x, Q' (g x) = Q' x := fun x => by
    change Q' (g₀ x) = Q' x
    rw [← j.map_app, hg₀, hA, LinearEquiv.coe_coe, specP_isometry, j.map_app]
  obtain ⟨h, hh⟩ := gspin_specP_surjective_SO Q' hQ' g hgiso hgdet
  have hmapj : ∀ y, specP Q (GSpin.map j hQ' h) (j y) = j (g₀ y) := fun y => by
    rw [specP_map_apply, hh]; rfl
  refine ⟨m * (GSpin.map j hQ' h)⁻¹, (flagStab F).mul_mem (hs.flagLevi_le_flagStab hm)
    ((flagStab F).inv_mem (GSpin.map_mem_flagStab j hQ' F horth h)), h, u, hu, by group, ?_⟩
  intro w
  obtain ⟨y, rfl⟩ : ∃ y, g y = w := g.surjective w
  have hy : j (g y) = specP Q (GSpin.map j hQ' h) (j y) := (hmapj y).symm
  have hinv : specP Q (GSpin.map j hQ' h)⁻¹ (specP Q (GSpin.map j hQ' h) (j y)) = j y := by
    simp
  rw [hy, specP_mul_apply, hinv]
  change A (j y) = specP Q (GSpin.map j hQ' h) (j y)
  rw [hmapj, hg₀]

end OneFactor

section Levi

open Module

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- **Both factors**: an element `p` of `P = P_{F_W} × P_{F_V}` is, modulo `U`, `c · q` with
`q = (GSpin.map jW hW, GSpin.map jV hV)` and `c ∈ P` commuting with every
`(GSpin.map jW aW, GSpin.map jV aV)` (`exists_mul_map_mul_of_mem_flagStab` on each factor). -/
theorem exists_pair_decomp {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {XW XV : Type} [AddCommGroup XW] [Module F XW] [FiniteDimensional F XW]
    [AddCommGroup XV] [Module F XV] [FiniteDimensional F XV]
    {QXW : QuadraticForm F XW} {QXV : QuadraticForm F XV} (hXW : IsNondeg QXW) (hXV : IsNondeg QXV)
    (jW : QXW →qᵢ d.QW) (jV : QXV →qᵢ d.QV)
    (hjW : ∀ x, ∀ z ∈ FW.top, QuadraticMap.polar d.QW (jW x) z = 0)
    (hjV : ∀ y, ∀ z ∈ FV.top, QuadraticMap.polar d.QV (jV y) z = 0)
    (hdW : finrank F XW + 2 * finrank F FW.top = d.m)
    (hdV : finrank F XV + 2 * finrank F FV.top = d.m + 2 * d.r + 1)
    (p : ↥(d.whittB FW FV)) :
    ∃ (c : ↥(d.whittB FW FV)) (hW : GSpin QXW) (hV : GSpin QXV) (q : ↥(d.whittB FW FV)),
      (q : ↥d.G) = d.pair (GSpin.map jW hXW hW, GSpin.map jV hXV hV) ∧
      (QuotientGroup.mk p : d.LeviQuot FW FV) = QuotientGroup.mk c * QuotientGroup.mk q ∧
      ∀ (aW : GSpin QXW) (aV : GSpin QXV),
        Commute (c : ↥d.G) (d.pair (GSpin.map jW hXW aW, GSpin.map jV hXV aV)) := by
  have hp := p.2
  obtain ⟨cW, hcW, hW, uW, huW, hpW, hfixW⟩ := exists_mul_map_mul_of_mem_flagStab d.nondeg hXW FW
    jW hjW (by rw [finrank_fin_fun]; exact hdW) hp.1
  obtain ⟨cV, hcV, hV, uV, huV, hpV, hfixV⟩ := exists_mul_map_mul_of_mem_flagStab d.nondeg_QV hXV FV
    jV hjV (by rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]; omega) hp.2
  have hcmem : d.pair (cW, cV) ∈ d.whittB FW FV := ⟨hcW, hcV⟩
  have hqmem : d.pair (GSpin.map jW hXW hW, GSpin.map jV hXV hV) ∈ d.whittB FW FV :=
    ⟨GSpin.map_mem_flagStab jW hXW FW hjW hW, GSpin.map_mem_flagStab jV hXV FV hjV hV⟩
  have humem : d.pair (uW, uV) ∈ d.whittB FW FV := ⟨huW.1, huV.1⟩
  refine ⟨⟨_, hcmem⟩, hW, hV, ⟨_, hqmem⟩, rfl, ?_, fun aW aV => ?_⟩
  · have hpu : p = ⟨_, hcmem⟩ * ⟨_, hqmem⟩ * ⟨_, humem⟩ := by
      apply Subtype.ext
      change (p : ↥d.G) = d.pair (cW, cV) * d.pair (_, _) * d.pair (uW, uV)
      rw [← map_mul, ← map_mul, ← d.pair_fst_snd p]
      congr 1
      exact Prod.ext hpW hpV
    have hu1 : (QuotientGroup.mk (⟨_, humem⟩ : ↥(d.whittB FW FV)) : d.LeviQuot FW FV) = 1 := by
      rw [QuotientGroup.eq_one_iff]
      exact ⟨huW, huV⟩
    rw [hpu, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hu1, mul_one]
  · have hW' := GSpin.commute_map_of_specP_eq jW hXW hfixW aW
    have hV' := GSpin.commute_map_of_specP_eq jV hXV hfixV aV
    change d.pair (cW, cV) * _ = _ * d.pair (cW, cV)
    rw [← map_mul, ← map_mul]
    congr 1
    exact Prod.ext hW'.eq hV'.eq

/-- **The Levi quotient is `C · ι(G̃(F))`** (the input `hstr` of `exists_leviFactor_of_commute_mul`):
every `m ∈ M = P/U` is `c · ι(g)` with `c` commuting with `ι(G̃(F))`.  Both the direct and the
swapped Levi embeddings are covered. -/
theorem IsLeviEmbedding.exists_commute_mul {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot FW FV} (hι : d.IsLeviEmbedding FW FV d' ι)
    (m : d.LeviQuot FW FV) :
    ∃ (c : d.LeviQuot FW FV) (g : ↥d'.G), m = c * ι g ∧ ∀ g', Commute c (ι g') := by
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective m
  have key : ∀ (c q : ↥(d.whittB FW FV)) (g : ↥d'.G), ι g = QuotientGroup.mk q →
      (QuotientGroup.mk p : d.LeviQuot FW FV) = QuotientGroup.mk c * QuotientGroup.mk q →
      (∀ g', ∃ q' : ↥(d.whittB FW FV), ι g' = QuotientGroup.mk q' ∧
        Commute (c : ↥d.G) (q' : ↥d.G)) →
      ∃ (c : d.LeviQuot FW FV) (g : ↥d'.G), QuotientGroup.mk p = c * ι g ∧
        ∀ g', Commute c (ι g') := by
    intro c q g hg hpq hc
    refine ⟨QuotientGroup.mk c, g, by rw [hg, hpq], fun g' => ?_⟩
    obtain ⟨q', hq', hcq'⟩ := hc g'
    rw [hq']
    change QuotientGroup.mk c * QuotientGroup.mk q' = QuotientGroup.mk q' * QuotientGroup.mk c
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1
    exact Subtype.ext hcq'.eq
  have fW : finrank F (Fin d'.m → F) = d'.m := finrank_fin_fun F
  have fV : finrank F d'.V = d'.m + (2 * d'.r + 1) := by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]
  rcases hι with ⟨jW, jV, hjW, hjV, hdW, hdV, hg⟩ | ⟨jW, jV, hjW, hjV, hdW, hdV, hg⟩
  · obtain ⟨c, hW, hV, q, hq, hpq, hcomm⟩ := d.exists_pair_decomp d'.nondeg d'.nondeg_QV jW jV
      hjW hjV (by omega) (by omega) p
    refine key c q (d'.pair (hW, hV)) ?_ hpq fun g' => ?_
    · obtain ⟨p', hp', hι'⟩ := hg (d'.pair (hW, hV))
      rw [hι']
      congr 1
      exact Subtype.ext (hp'.trans hq.symm)
    · obtain ⟨p', hp', hι'⟩ := hg g'
      exact ⟨p', hι', hp' ▸ hcomm _ _⟩
  · obtain ⟨c, hW, hV, q, hq, hpq, hcomm⟩ := d.exists_pair_decomp d'.nondeg_QV d'.nondeg jW jV
      hjW hjV (by omega) (by omega) p
    refine key c q (d'.pair (hV, hW)) ?_ hpq fun g' => ?_
    · obtain ⟨p', hp', hι'⟩ := hg (d'.pair (hV, hW))
      rw [hι']
      congr 1
      exact Subtype.ext (hp'.trans hq.symm)
    · obtain ⟨p', hp', hι'⟩ := hg g'
      exact ⟨p', hι', hp' ▸ hcomm _ _⟩

end GGPData

end Levi

end GSpinGGP
