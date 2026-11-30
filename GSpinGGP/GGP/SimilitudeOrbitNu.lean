/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.RegularOrbitClass

/-!
# Similitudes carrying `O_ν` to `O_{ν'}`

Let `U` be a nondegenerate even-dimensional (`dim U = 2k + 2`) orthogonal summand of `(W, q)`, and
suppose both `O_ν` and `O_{ν'}` (`IsInOrbitNu`) are nonempty on `U`. Then `U` has a proper
similitude `s` of factor `λ = ν'/ν` (`q(s u) = λ q(u)`, `det s = λ^{k+1}`), and `s N s⁻¹ ∈ O_{ν'}`
for every `N ∈ O_ν`.

* `isInOrbitNu_conj_of_similitude`: a similitude of `U` of factor `λ` carries `O_ν` to `O_{λν}`.
* `exists_similitude_of_isInOrbitNu_top`: the similitude exists. With `N ∈ O_ν`, `N' ∈ O_{ν'}`,
  `U = F d₀ ⊥ F e ⊥ S` and `U = F d₀' ⊥ F e' ⊥ S'` with `S, S'` split; `(U, λq)` and `(U, q)` have
  the same discriminant (`λ^{2k+2}` is a square), the parts `F e ⊥ S` of `(U, λq)` and `F e' ⊥ S'`
  of `(U, q)` are isometric (`λ q(e) = ν' = q(e')`, scaled split forms are split), so the lines
  `(F d₀, λq)` and `(F d₀', q)` have the same discriminant, hence are isometric.
* `exists_similitude_det_of_isInOrbitNu_top`: `det s = ±λ^{k+1}` (Gram determinants); compose with a
  reflection to make it `λ^{k+1}`.
* `exists_similitude_isInOrbitNu`: the statement on an orthogonal summand `U ⊆ W`, extended by the
  identity on `U^⊥`.
-/

noncomputable section

open Module

namespace GSpinGGP

open QuadClassify SingleBlock

section Scale

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]

theorem bform_smul (c : K) (Q : QuadraticForm K V) (x y : V) :
    bform (c • Q) x y = c * bform Q x y := by
  simp [bform, QuadraticMap.associated_apply, smul_sub]

theorem isNondeg_smul {c : K} (hc : c ≠ 0) {Q : QuadraticForm K V} (hQ : IsNondeg Q) :
    IsNondeg (c • Q) := by
  rw [isNondeg_iff] at hQ ⊢
  intro x hx
  exact hQ x fun y => by
    have := hx y
    rw [bform_smul] at this
    exact (mul_eq_zero.1 this).resolve_left hc

omit [Invertible (2 : K)] in
theorem wittIndex_smul {c : K} (hc : c ≠ 0) (Q : QuadraticForm K V) :
    wittIndex (c • Q) = wittIndex Q := by
  unfold wittIndex IsTotallyIsotropic
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]

omit [Invertible (2 : K)] in
theorem smul_comp {V₂ : Type*} [AddCommGroup V₂] [Module K V₂] (c : K) (Q : QuadraticForm K V)
    (f : V₂ →ₗ[K] V) : (c • Q).comp f = c • Q.comp f := by
  ext; rfl

omit [Invertible (2 : K)] in
theorem isSplitQF_smul {c : K} (hc : c ≠ 0) {Q : QuadraticForm K V} (hQ : IsSplitQF Q) :
    IsSplitQF (c • Q) := by
  unfold IsSplitQF at hQ ⊢
  rwa [wittIndex_smul hc]

/-- Lines spanned by vectors of the same length, for two forms. -/
def lineIsoOf {V₂ : Type*} [AddCommGroup V₂] [Module K V₂] {Q₁ : QuadraticForm K V}
    {Q₂ : QuadraticForm K V₂} {e : V} {e' : V₂} (he : e ≠ 0) (he' : e' ≠ 0) (hQ : Q₁ e = Q₂ e') :
    (Q₁.comp (K ∙ e).subtype).IsometryEquiv (Q₂.comp (K ∙ e').subtype) where
  toLinearEquiv := (LinearEquiv.toSpanNonzeroSingleton K V e he).symm.trans
    (LinearEquiv.toSpanNonzeroSingleton K V₂ e' he')
  map_app' x := by
    set c := (LinearEquiv.toSpanNonzeroSingleton K V e he).symm x
    have hx : x = LinearEquiv.toSpanNonzeroSingleton K V e he c := by
      rw [LinearEquiv.apply_symm_apply]
    change Q₂ ((LinearEquiv.toSpanNonzeroSingleton K V₂ e' he' c : K ∙ e') : V₂) = Q₁ (x : V)
    rw [hx, LinearEquiv.toSpanNonzeroSingleton_apply, LinearEquiv.toSpanNonzeroSingleton_apply]
    simp only [QuadraticMap.map_smul, hQ]

/-- The basis `(e)` of the line `K e`. -/
def lineBasis {e : V} (he : e ≠ 0) : Basis (Fin 1) K (K ∙ e) :=
  (Basis.singleton (Fin 1) K).map (LinearEquiv.toSpanNonzeroSingleton K V e he)

theorem gdet_lineBasis (Q : QuadraticForm K V) {e : V} (he : e ≠ 0) :
    gdet (Q.comp (K ∙ e).subtype) (lineBasis he) = Q e := by
  rw [gdet, Matrix.det_unique, QuadraticForm.toMatrix, LinearMap.toMatrix₂_apply]
  simp [lineBasis, QuadraticMap.associated_eq_self_apply]

theorem gdet_smul [FiniteDimensional K V] (c : K) (Q : QuadraticForm K V) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι K V) :
    gdet (c • Q) b = c ^ Fintype.card ι * gdet Q b := by
  rw [gdet, gdet, ← Matrix.det_smul]
  congr 1
  ext i j
  simp [QuadraticForm.toMatrix, LinearMap.toMatrix₂_apply]

end Scale

section Similitude

variable {F : Type*} [NontriviallyNormedField F] [LocalField F]
variable {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W] {Q : QuadraticForm F W}

omit [FiniteDimensional F W] in
/-- A similitude of `U` of factor `λ` scales `b` on `U` by `λ`. -/
theorem bform_similitude {U : Submodule F W} {lam : F} (s : W →ₗ[F] W)
    (hsQ : ∀ u ∈ U, Q (s u) = lam * Q u) {a b : W} (ha : a ∈ U)
    (hb : b ∈ U) : bform Q (s a) (s b) = lam * bform Q a b := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h2
  rw [← polar_eq_two_mul_bform, QuadraticMap.polar, ← map_add, hsQ _ (U.add_mem ha hb), hsQ _ ha,
    hsQ _ hb, show 2 * (lam * bform Q a b) = lam * (2 * bform Q a b) by ring,
    ← polar_eq_two_mul_bform, QuadraticMap.polar]
  ring

/-- **A similitude of factor `λ` carries `O_ν` to `O_{λν}`**: the data `(d₀, U₁, e)` of `N` go to
`(s d₀, s U₁, s e)`; `q(s e) = λν`, and `s(U₁ ∩ e^⊥) = s U₁ ∩ (s e)^⊥` carries `λq`, which is split
with `q`. -/
theorem isInOrbitNu_conj_of_similitude {U : Submodule F W} {ν lam : F} (hlam : lam ≠ 0)
    (s : W ≃ₗ[F] W) (hsU : U.map (s : W →ₗ[F] W) = U) (hsQ : ∀ u ∈ U, Q (s u) = lam * Q u)
    {N : Module.End F W} (h : IsInOrbitNu Q U ν N) :
    IsInOrbitNu Q U (lam * ν) (s.conj N) := by
  obtain ⟨d₀, U₁, h1, h2, h3, h4, h5, h6, h7, ⟨u, hu, hu'⟩, e, he, hQe, hsplit⟩ := h
  have hsU' : ∀ u ∈ U, s u ∈ U := fun u hu => hsU ▸ ⟨u, hu, rfl⟩
  have hb : ∀ a ∈ U, ∀ c ∈ U, bform Q (s a) (s c) = lam * bform Q a c := fun a ha c hc =>
    bform_similitude (s : W →ₗ[F] W) hsQ ha hc
  have hconj : ∀ v, s.conj N v = s (N (s.symm v)) := fun v => rfl
  have hpow : ∀ k : ℕ, ∀ v, (s.conj N ^ k) v = s ((N ^ k) (s.symm v)) := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih => intro v; rw [pow_succ, mul_apply_eq_comp, ih, hconj, pow_succ,
        mul_apply_eq_comp, LinearEquiv.symm_apply_apply]
  refine ⟨s d₀, U₁.map (s : W →ₗ[F] W), hsU' _ h1, by rw [hsQ _ h1]; exact mul_ne_zero hlam h2,
    ?_, ?_, ?_, ?_, ?_, ⟨s u, ⟨u, hu, rfl⟩, ?_⟩, s e, ⟨e, he, rfl⟩,
    by rw [hsQ _ (h3 he), hQe], ?_⟩
  · rw [← hsU]; exact Submodule.map_mono h3
  · rintro _ ⟨w, hw, rfl⟩
    rw [LinearEquiv.coe_coe, hb _ h1 _ (h3 hw), h4 w hw, mul_zero]
  · rw [← hsU, ← h5, Submodule.map_sup, Submodule.map_span, Set.image_singleton,
      LinearEquiv.coe_coe]
  · rw [hconj, LinearEquiv.symm_apply_apply, h6, map_zero]
  · rintro _ ⟨w, hw, rfl⟩
    rw [LinearEquiv.coe_coe, hconj, LinearEquiv.symm_apply_apply]
    exact ⟨_, h7 w hw, rfl⟩
  · rw [LinearEquiv.finrank_map_eq, hpow, LinearEquiv.symm_apply_apply]
    exact fun h0 => hu' (s.injective (by rw [h0, map_zero]))
  · set S := U₁ ⊓ (bform Q).orthogonal (F ∙ e)
    have hS : U₁.map (s : W →ₗ[F] W) ⊓ (bform Q).orthogonal (F ∙ s e) =
        S.map (s : W →ₗ[F] W) := by
      ext x
      simp only [Submodule.mem_inf, S, Submodule.mem_map_equiv, mem_orthogonal_span_singleton]
      refine and_congr_right fun hx => ?_
      rw [← LinearEquiv.apply_symm_apply s x, hb _ (h3 he) _ (h3 hx),
        LinearEquiv.symm_apply_apply]
      exact ⟨fun h0 => (mul_eq_zero.1 h0).resolve_left hlam, fun h0 => by rw [h0, mul_zero]⟩
    rw [hS]
    let iso : ((lam • Q).comp S.subtype).IsometryEquiv (Q.comp (S.map (s : W →ₗ[F] W)).subtype) :=
      { toLinearEquiv := s.submoduleMap S
        map_app' := fun v => hsQ v (h3 (Submodule.mem_inf.1 v.property).1) }
    have hsp : IsSplitQF ((lam • Q).comp S.subtype) := by
      rw [smul_comp]; exact isSplitQF_smul hlam hsplit
    unfold IsSplitQF at hsp ⊢
    rw [← LinearEquiv.finrank_eq iso.toLinearEquiv, ← wittIndex_eq_of_isometryEquiv iso]
    exact hsp

/-- `(Q, ⊤)` as an isometry with `Q`. -/
def topIso (Q : QuadraticForm F W) : (Q.comp (⊤ : Submodule F W).subtype).IsometryEquiv Q where
  toLinearEquiv := Submodule.topEquiv
  map_app' _ := rfl

/-- **`λ = ν'/ν` is a similitude factor** when `O_ν` and `O_{ν'}` are both nonempty on a
nondegenerate space of dimension `2k + 2`: `(W, λq) ≅ (W, q)`. -/
theorem exists_similitude_of_isInOrbitNu_top (hQ : IsNondeg Q) {k : ℕ}
    (hdim : finrank F W = 2 * k + 2) {ν ν' : F} (hν : ν ≠ 0) (hν' : ν' ≠ 0)
    {N N' : Module.End F W} (h : IsInOrbitNu Q ⊤ ν N) (h' : IsInOrbitNu Q ⊤ ν' N') :
    Nonempty (((ν' / ν) • Q).IsometryEquiv Q) := by
  classical
  set lam := ν' / ν with hlam_def
  have hlam : lam ≠ 0 := div_ne_zero hν' hν
  obtain ⟨d₀, U₁, e, hd, horth, hspan, -, -, -, hU₁, hdimU, he, hQe, hsplit, hSnd, hSdim⟩ :=
    isInOrbitNu_top_data hQ hdim hν h
  obtain ⟨d₀', U₁', e', hd', horth', hspan', -, -, -, hU₁', hdimU', he', hQe', hsplit', hSnd',
    hSdim'⟩ := isInOrbitNu_top_data hQ hdim hν' h'
  set Q' := lam • Q with hQ'_def
  have hb' : ∀ x y, bform Q' x y = lam * bform Q x y := bform_smul lam Q
  have hd0 : d₀ ≠ 0 := fun h0 => hd (by rw [h0, QuadraticMap.map_zero])
  have hd0' : d₀' ≠ 0 := fun h0 => hd' (by rw [h0, QuadraticMap.map_zero])
  have hQe0 : Q e ≠ 0 := by rw [hQe]; exact hν
  have hQe0' : Q e' ≠ 0 := by rw [hQe']; exact hν'
  have he0 : e ≠ 0 := fun h0 => hQe0 (by rw [h0, QuadraticMap.map_zero])
  have he0' : e' ≠ 0 := fun h0 => hQe0' (by rw [h0, QuadraticMap.map_zero])
  have hdisj : ∀ {d : W} {U : Submodule F W}, Q d ≠ 0 → (∀ u ∈ U, bform Q d u = 0) →
      Disjoint (F ∙ d) U := by
    intro d U hd horth
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have := horth _ hx'
    rw [map_smul, QuadraticMap.associated_eq_self_apply, smul_eq_mul] at this
    rw [(mul_eq_zero.1 this).resolve_right hd, zero_smul]
  have horthL : ∀ {d : W} {U : Submodule F W}, (∀ u ∈ U, bform Q d u = 0) →
      ∀ a ∈ F ∙ d, ∀ b ∈ U, bform Q a b = 0 := by
    intro d U horth a ha b hb
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    rw [LinearMap.map_smul₂, horth b hb, smul_zero]
  have hscale : ∀ {A B : Submodule F W}, (∀ a ∈ A, ∀ b ∈ B, bform Q a b = 0) →
      ∀ a ∈ A, ∀ b ∈ B, bform Q' a b = 0 := fun h a ha b hb => by rw [hb', h a ha b hb, mul_zero]
  obtain ⟨hS1, hS2, hS3⟩ := span_sup_inf_orthogonal (Q := Q) he hQe0
  obtain ⟨hS1', hS2', hS3'⟩ := span_sup_inf_orthogonal (Q := Q) he' hQe0'
  set S := U₁ ⊓ (bform Q).orthogonal (F ∙ e)
  set S' := U₁' ⊓ (bform Q).orthogonal (F ∙ e')
  -- `(U₁, λq) ≅ (U₁', q)`
  obtain ⟨J₀⟩ := nonempty_isometryEquiv_of_split (Q₁ := Q'.comp S.subtype)
    (Q₂ := Q.comp S'.subtype) (by rw [hQ'_def, smul_comp]; exact isNondeg_smul hlam hSnd) hSnd'
    (by rw [hQ'_def, smul_comp]; exact isSplitQF_smul hlam hsplit)
    hsplit' (hSdim.trans hSdim'.symm) ⟨k, by rw [hSdim]; ring⟩
  have hQ'e : Q' e = Q e' := by
    rw [hQ'_def, smul_apply, hQe, hQe', smul_eq_mul, hlam_def]
    field_simp
  let J : (Q'.comp U₁.subtype).IsometryEquiv (Q.comp U₁'.subtype) :=
    ((isoOfEq (Q := Q') hS1.symm).trans (orthSupIso (Q := Q') hS2 (hscale hS3)).symm).trans
      ((((lineIsoOf he0 he0' hQ'e).prod J₀).trans (orthSupIso hS2' hS3')).trans (isoOfEq hS1'))
  -- the whole spaces
  let I₁ : ((Q'.comp (F ∙ d₀).subtype).prod (Q'.comp U₁.subtype)).IsometryEquiv Q' :=
    (orthSupIso (Q := Q') (hdisj hd horth) (hscale (horthL horth))).trans
      ((isoOfEq hspan).trans (topIso Q'))
  let I₂ : ((Q.comp (F ∙ d₀').subtype).prod (Q.comp U₁'.subtype)).IsometryEquiv Q :=
    (orthSupIso (hdisj hd' horth') (horthL horth')).trans ((isoOfEq hspan').trans (topIso Q))
  -- `(W, λq)` and `(W, q)` have the same discriminant
  have hQQ : DiscRel Q' Q := by
    refine ⟨_, Module.finBasis F W, Module.finBasis F W, (lam ^ (k + 1))⁻¹,
      inv_ne_zero (pow_ne_zero _ hlam), ?_⟩
    rw [hQ'_def, gdet_smul, Fintype.card_fin]
    generalize gdet Q (Module.finBasis F W) = g
    rw [hdim]
    field_simp
    ring
  have hX := ((DiscRel.of_isometryEquiv I₁).trans hQQ).trans (DiscRel.of_isometryEquiv I₂).symm
  set bU := Module.finBasis F U₁
  obtain ⟨c, hc, hcd⟩ := hX.bases ((lineBasis hd0).prod bU)
    ((lineBasis hd0').prod (bU.map J.toLinearEquiv))
  rw [gdet_prod, gdet_prod, gdet_lineBasis, gdet_lineBasis, gdet_map_isometry J] at hcd
  have hg : gdet (Q'.comp U₁.subtype) bU ≠ 0 :=
    (isNondeg_iff_gdet_ne_zero _ bU).1 (by rw [hQ'_def, smul_comp]; exact isNondeg_smul hlam hU₁)
  have hdd : Q d₀' = c ^ 2 * Q' d₀ := by
    apply mul_right_cancel₀ hg
    rw [hcd]; ring
  -- the lines `(F d₀, λq) ≅ (F d₀', q)`
  have hcd0 : c⁻¹ • d₀' ≠ 0 := smul_ne_zero (inv_ne_zero hc) hd0'
  have hQL : Q' d₀ = Q (c⁻¹ • d₀') := by
    rw [QuadraticMap.map_smul, hdd, smul_eq_mul]
    field_simp
  let L : (Q'.comp (F ∙ d₀).subtype).IsometryEquiv (Q.comp (F ∙ d₀').subtype) :=
    (lineIsoOf hd0 hcd0 hQL).trans
      (isoOfEq (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hc)) d₀'))
  exact ⟨I₁.symm.trans ((L.prod J).trans I₂)⟩

/-- A similitude of factor `λ` of a nondegenerate space has `(det s)² = λ^{dim}`. -/
theorem det_sq_of_isometryEquiv_smul (hQ : IsNondeg Q) {lam : F}
    (f : (lam • Q).IsometryEquiv Q) :
    LinearMap.det (f.toLinearEquiv : W →ₗ[F] W) ^ 2 = lam ^ finrank F W := by
  classical
  set b := Module.finBasis F W
  have h1 := gdet_change Q b (b.map f.toLinearEquiv)
  rw [gdet_map_isometry f b, gdet_smul, Fintype.card_fin] at h1
  have h2 : b.toMatrix (b.map f.toLinearEquiv) =
      LinearMap.toMatrix b b (f.toLinearEquiv : W →ₗ[F] W) := by
    ext i j
    simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  rw [h2, LinearMap.det_toMatrix] at h1
  have hg : gdet Q b ≠ 0 := (isNondeg_iff_gdet_ne_zero Q b).1 hQ
  exact (mul_right_cancel₀ hg h1).symm

/-- **A proper similitude of factor `ν'/ν`** (`det = (ν'/ν)^{k+1}`) when `O_ν`, `O_{ν'}` are both
nonempty on a nondegenerate space of dimension `2k + 2`. -/
theorem exists_similitude_det_of_isInOrbitNu_top (hQ : IsNondeg Q) {k : ℕ}
    (hdim : finrank F W = 2 * k + 2) {ν ν' : F} (hν : ν ≠ 0) (hν' : ν' ≠ 0)
    {N N' : Module.End F W} (h : IsInOrbitNu Q ⊤ ν N) (h' : IsInOrbitNu Q ⊤ ν' N') :
    ∃ f : W ≃ₗ[F] W, (∀ v, Q (f v) = (ν' / ν) * Q v) ∧
      LinearMap.det (f : W →ₗ[F] W) = (ν' / ν) ^ (k + 1) := by
  obtain ⟨f⟩ := exists_similitude_of_isInOrbitNu_top hQ hdim hν hν' h h'
  have hfQ : ∀ v, Q (f.toLinearEquiv v) = (ν' / ν) * Q v := fun v => f.map_app v
  have hsq := det_sq_of_isometryEquiv_smul hQ f
  rw [hdim, show 2 * k + 2 = (k + 1) * 2 by ring, pow_mul] at hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hp | hn
  · exact ⟨f.toLinearEquiv, hfQ, hp⟩
  · obtain ⟨d₀, -, -, hd, -⟩ := h
    let r : W ≃ₗ[F] W := LinearEquiv.ofInvolutive (quadReflection Q d₀)
      (quadReflection_quadReflection Q hd)
    refine ⟨r.trans f.toLinearEquiv, fun v => ?_, ?_⟩
    · change Q (f.toLinearEquiv (quadReflection Q d₀ v)) = _
      rw [hfQ, quadReflection_isometry hd]
    · change LinearMap.det ((f.toLinearEquiv : W →ₗ[F] W) ∘ₗ quadReflection Q d₀) = _
      rw [LinearMap.det_comp, hn, det_quadReflection hd]
      ring

end Similitude

section Summand

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F]
variable {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/-- **A proper similitude of an orthogonal summand carrying `O_ν` to `O_{ν'}`**: if `U ⊆ W` is a
nondegenerate orthogonal summand of dimension `2k + 2` and `N ∈ O_ν(U)`, `N' ∈ O_{ν'}(U)`, there
is `s ∈ GL(W)`, the identity on `U^⊥`, with `q(s u) = (ν'/ν) q(u)` on `U`, `det s = (ν'/ν)^{k+1}`,
and `s N s⁻¹ ∈ O_{ν'}(U)`. -/
theorem exists_similitude_isInOrbitNu {Q : QuadraticForm F W} (hQ : IsNondeg Q)
    {U : Submodule F W} (hc : IsCompl U ((bform Q).orthogonal U)) {k : ℕ}
    (hdim : finrank F U = 2 * k + 2) {ν ν' : F} (hν : ν ≠ 0) (hν' : ν' ≠ 0)
    {N N' : Module.End F W} (h : IsInOrbitNu Q U ν N) (h' : IsInOrbitNu Q U ν' N') :
    ∃ s : W ≃ₗ[F] W, (∀ u ∈ U, s u ∈ U ∧ Q (s u) = (ν' / ν) * Q u) ∧
      (∀ b ∈ (bform Q).orthogonal U, s b = b) ∧
      LinearMap.det (s : W →ₗ[F] W) = (ν' / ν) ^ (k + 1) ∧
      IsInOrbitNu Q U ν' (s.conj N) := by
  have horth : ∀ u ∈ U, ∀ w ∈ (bform Q).orthogonal U, bform Q u w = 0 :=
    fun u hu w hw => hw u hu
  have hU : IsNondeg (Q.comp U.subtype) := isNondeg_comp_subtype horth hQ hc
  have hNU := mapsTo_of_isInOrbitNu h
  have hNU' := mapsTo_of_isInOrbitNu h'
  obtain ⟨f, hfQ, hfdet⟩ := exists_similitude_det_of_isInOrbitNu_top hU hdim hν hν'
    (isInOrbitNu_restrict hNU h) (isInOrbitNu_restrict hNU' h')
  set e := Submodule.prodEquivOfIsCompl U ((bform Q).orthogonal U) hc
  set s : W ≃ₗ[F] W := e.symm.trans ((f.prodCongr (LinearEquiv.refl F _)).trans e)
  have hsU : ∀ u : U, s u = f u := fun u => by
    change (e ((f.prodCongr (LinearEquiv.refl F _)) (e.symm u))) = _
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
    change ((f u : U) : W) + ((0 : (bform Q).orthogonal U) : W) = f u
    rw [Submodule.coe_zero, add_zero]
  have hsB : ∀ b : (bform Q).orthogonal U, s b = b := fun b => by
    change (e ((f.prodCongr (LinearEquiv.refl F _)) (e.symm b))) = _
    rw [Submodule.prodEquivOfIsCompl_symm_apply_right]
    change ((f 0 : U) : W) + ((b : (bform Q).orthogonal U) : W) = b
    rw [map_zero, Submodule.coe_zero, zero_add]
  have hsQ : ∀ u ∈ U, s u ∈ U ∧ Q (s u) = (ν' / ν) * Q u := fun u hu => by
    rw [hsU ⟨u, hu⟩]
    exact ⟨(f ⟨u, hu⟩).property, hfQ ⟨u, hu⟩⟩
  have hmap : U.map (s : W →ₗ[F] W) = U := by
    refine le_antisymm ?_ fun u hu => ⟨f.symm ⟨u, hu⟩, (f.symm ⟨u, hu⟩).property, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩; exact (hsQ u hu).1
    · rw [LinearEquiv.coe_coe, hsU, LinearEquiv.apply_symm_apply]
  refine ⟨s, hsQ, fun b hb => hsB ⟨b, hb⟩, ?_, ?_⟩
  · have : (s : W →ₗ[F] W) = (e : (U × (bform Q).orthogonal U) →ₗ[F] W) ∘ₗ
        ((f : U →ₗ[F] U).prodMap LinearMap.id) ∘ₗ
          ((e.symm : W ≃ₗ[F] (U × (bform Q).orthogonal U)) :
            W →ₗ[F] (U × (bform Q).orthogonal U)) := by
      ext x
      rfl
    rw [this, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one, hfdet]
  · have := isInOrbitNu_conj_of_similitude (div_ne_zero hν' hν) s hmap (fun u hu => (hsQ u hu).2) h
    rwa [div_mul_cancel₀ _ hν] at this

end Summand

end GSpinGGP
