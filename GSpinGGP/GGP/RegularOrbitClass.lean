/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.QuadClassify
import GSpinGGP.Foundations.SingleBlock
import GSpinGGP.Foundations.OrthogonalSum
import GSpinGGP.Foundations.SoSplit
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Extension
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

/-!
# Rational classification of single-block nilpotent skew maps and of the orbit `O_ν`

Let `(V, q)` be a nondegenerate quadratic space of odd dimension `2k + 1` over a field of
characteristic `≠ 2`, and `N ∈ so(V)` nilpotent with `N^{2k} ≠ 0` (one Jordan block). The normal
form of a cyclic vector is in `Foundations/SingleBlock.lean`.

* `gdet_chainBasis`: in a normalized chain basis the Gram determinant is `β^{2k+1} det (antiDiag k)`.
* `exists_isometryEquiv_conj_of_pow_ne_zero`: two such pairs `(V₁, N₁)`, `(V₂, N₂)` with `V₁ ≅ V₂`
  are isometric: `β₂/β₁` is a square since `β^{2k+1}` is the Gram determinant up to a constant.
* `exists_isometry_det_one_conj_of_pow_ne_zero`: on one space the isometry can be taken in `SO(V)`
  (compose with `−1`, which commutes with `N` and has determinant `−1`).
* `exists_isometry_det_one_conj_of_isInOrbitNu`: Luo's orbit `O_ν` (`IsInOrbitNu`, after
  Waldspurger 2010 §7.1 / Luo §2.1) on a space of dimension `2k + 2` is a single `SO(V)`-orbit.
* `exists_isometry_det_one_conj_of_pow_ne_zero_sub`, `exists_isometry_det_one_conj_of_isInOrbitNu_sub`:
  the same on an orthogonal summand `U` of `V = U ⊥ B`, by an element of `SO(V)` fixing `B` pointwise
  (`extendById`).
-/


noncomputable section

open Module

namespace GSpinGGP

namespace SingleBlock

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V]

section Chain

variable [FiniteDimensional K V] {Q : QuadraticForm K V} {N : Module.End K V}

omit [FiniteDimensional K V] in
/-- The Gram determinant of a normalized chain basis is `β^{2k+1} det M₀`. -/
theorem gdet_chainBasis {k : ℕ} (hdim : finrank K V = 2 * k + 1)
    (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w)) (hk : N ^ (2 * k + 1) = 0) {x : V}
    (hx : (N ^ (2 * k)) x ≠ 0) (hx' : (N ^ (2 * k + 1)) x = 0)
    (hnorm : ∀ l < 2 * k, bform Q x ((N ^ l) x) = 0) :
    QuadClassify.gdet Q (chainBasis hdim N hx hx') =
      bform Q x ((N ^ (2 * k)) x) ^ (2 * k + 1) * (antiDiag k).det := by
  have : QuadraticForm.toMatrix (chainBasis hdim N hx hx') Q =
      bform Q x ((N ^ (2 * k)) x) • antiDiag k := by
    ext i j
    simp only [QuadraticForm.toMatrix, LinearMap.toMatrix₂_apply, chainBasis_apply, antiDiag,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [bform_chain_normal hN hk hnorm _ _]
    split_ifs <;> ring
  unfold QuadClassify.gdet
  rw [this, Matrix.det_smul, Fintype.card_fin]


end Chain

section Iso

variable [FiniteDimensional K V] {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
  [FiniteDimensional K V₂]

open QuadClassify in
/-- **Single-block nilpotent skew maps on isometric spaces are conjugate.**  If `(V, q) ≅ (V₂, q₂)`
are nondegenerate of dimension `2k + 1` and `N, N₂` are nilpotent skew with `N^{2k}, N₂^{2k} ≠ 0`,
some isometry `φ : V ≅ V₂` has `φ N = N₂ φ`.  Normalize cyclic vectors `v, w`
(`exists_normal_vector`): the Gram matrices are `β M₀` and `β₂ M₀`, so comparing Gram
determinants `β₂^{2k+1} = D² β^{2k+1}` and `β/β₂` is a square `a²`; then `N^i v ↦ N₂^i (a w)`. -/
theorem exists_isometryEquiv_conj_of_pow_ne_zero {Q : QuadraticForm K V}
    {Q₂ : QuadraticForm K V₂} (hQ : IsNondeg Q) (I : Q.IsometryEquiv Q₂) {k : ℕ}
    (hdim : finrank K V = 2 * k + 1) {N : Module.End K V} {N₂ : Module.End K V₂}
    (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w))
    (hN₂ : ∀ u w, bform Q₂ (N₂ u) w = -bform Q₂ u (N₂ w))
    (hn : IsNilpotent N) (hn₂ : IsNilpotent N₂) (hp : N ^ (2 * k) ≠ 0)
    (hp₂ : N₂ ^ (2 * k) ≠ 0) :
    ∃ φ : Q.IsometryEquiv Q₂, ∀ x, φ (N x) = N₂ (φ x) := by
  classical
  have hdim₂ : finrank K V₂ = 2 * k + 1 := I.toLinearEquiv.finrank_eq.symm.trans hdim
  have hQ₂ : IsNondeg Q₂ := (DiscRel.of_isometryEquiv I).isNondeg hQ
  obtain ⟨v₀, hv₀⟩ : ∃ v, (N ^ (2 * k)) v ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (LinearMap.ext h)
  obtain ⟨w₀, hw₀⟩ : ∃ w, (N₂ ^ (2 * k)) w ≠ 0 := by
    by_contra h
    push Not at h
    exact hp₂ (LinearMap.ext h)
  have hk := pow_eq_zero_of_finrank_eq hdim hn
  have hk₂ := pow_eq_zero_of_finrank_eq hdim₂ hn₂
  obtain ⟨v, hv1, -, hv3⟩ := exists_normal_vector hN hk v₀ (bform_top_ne_zero hQ hN hdim hk hv₀)
  obtain ⟨w, hw1, -, hw3⟩ :=
    exists_normal_vector hN₂ hk₂ w₀ (bform_top_ne_zero hQ₂ hN₂ hdim₂ hk₂ hw₀)
  have hv : (N ^ (2 * k)) v ≠ 0 := hv1 ▸ hv₀
  have hw : (N₂ ^ (2 * k)) w ≠ 0 := hw1 ▸ hw₀
  have hz : ∀ l, 2 * k + 1 ≤ l → ∀ x, (N ^ l) x = 0 := fun l hl x => by
    rw [← Nat.add_sub_cancel' hl, pow_add, hk, zero_mul, LinearMap.zero_apply]
  have hz₂ : ∀ l, 2 * k + 1 ≤ l → ∀ x, (N₂ ^ l) x = 0 := fun l hl x => by
    rw [← Nat.add_sub_cancel' hl, pow_add, hk₂, zero_mul, LinearMap.zero_apply]
  set β := bform Q v ((N ^ (2 * k)) v) with hβdef
  set β₂ := bform Q₂ w ((N₂ ^ (2 * k)) w) with hβ₂def
  have hβ : β ≠ 0 := bform_top_ne_zero hQ hN hdim hk hv
  have hβ₂ : β₂ ≠ 0 := bform_top_ne_zero hQ₂ hN₂ hdim₂ hk₂ hw
  -- Gram determinants
  set M₀ := antiDiag (K := K) k
  set b := chainBasis hdim N hv (by rw [hk, LinearMap.zero_apply]) with hb
  set b₂ := chainBasis hdim₂ N₂ hw (by rw [hk₂, LinearMap.zero_apply]) with hb₂
  have hd1 := gdet_chainBasis hdim hN hk hv (by rw [hk, LinearMap.zero_apply]) hv3
  have hd2 := gdet_chainBasis hdim₂ hN₂ hk₂ hw (by rw [hk₂, LinearMap.zero_apply]) hw3
  have hch := gdet_change Q₂ (b.map I.toLinearEquiv) b₂
  rw [gdet_map_isometry] at hch
  set D := ((b.map I.toLinearEquiv).toMatrix b₂).det
  have hD : D ≠ 0 := det_basis_toMatrix_ne_zero _ _
  have hne : gdet Q b ≠ 0 := (isNondeg_iff_gdet_ne_zero Q b).1 hQ
  have hM₀ne : M₀.det ≠ 0 := right_ne_zero_of_mul (hd1 ▸ hne)
  have hpow : β₂ ^ (2 * k + 1) = D ^ 2 * β ^ (2 * k + 1) := by
    apply mul_right_cancel₀ hM₀ne
    rw [← hd2, hch, hd1]
    ring
  -- the square root `a` of `β / β₂`
  set r := β / β₂ with hr
  have hr0 : r ≠ 0 := div_ne_zero hβ hβ₂
  set a := D⁻¹ / r ^ k with ha
  have ha0 : a ≠ 0 := div_ne_zero (inv_ne_zero hD) (pow_ne_zero _ hr0)
  have ha2 : a ^ 2 * β₂ = β := by
    have hr' : D ^ 2 * r ^ (2 * k + 1) = 1 := by
      rw [hr, div_pow, hpow]
      field_simp
    have hrk : r ^ (2 * k) ≠ 0 := pow_ne_zero _ hr0
    have : a ^ 2 = r := by
      rw [ha, div_pow, inv_pow, ← pow_mul, show k * 2 = 2 * k by ring]
      field_simp
      linear_combination -hr'
    rw [this, hr]
    field_simp
  -- the rescaled cyclic vector
  set w' := a • w with hw'
  have hw'1 : (N₂ ^ (2 * k)) w' ≠ 0 := by
    rw [hw', map_smul]
    exact smul_ne_zero ha0 hw
  have hw'2 : (N₂ ^ (2 * k + 1)) w' = 0 := by rw [hk₂, LinearMap.zero_apply]
  have hw'b : ∀ l, bform Q₂ w' ((N₂ ^ l) w') = a ^ 2 * bform Q₂ w ((N₂ ^ l) w) := fun l => by
    simp only [hw', map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hw'3 : ∀ l < 2 * k, bform Q₂ w' ((N₂ ^ l) w') = 0 := fun l hl => by
    rw [hw'b, hw3 l hl, mul_zero]
  set b₂' := chainBasis hdim₂ N₂ hw'1 hw'2
  set φ : V ≃ₗ[K] V₂ := b.equiv b₂' (Equiv.refl _) with hφ
  have hφpow : ∀ j : ℕ, φ ((N ^ j) v) = (N₂ ^ j) w' := fun j => by
    by_cases hj : j ≤ 2 * k
    · have h1 : (N ^ j) v = b ⟨j, by omega⟩ := by rw [hb, chainBasis_apply]
      have h2 : (N₂ ^ j) w' = b₂' ⟨j, by omega⟩ := by rw [chainBasis_apply]
      rw [h1, h2, hφ, Basis.equiv_apply, Equiv.refl_apply]
    · rw [hz j (by omega), hz₂ j (by omega), map_zero]
  have hφb : ∀ x y, bform Q₂ (φ x) (φ y) = bform Q x y := by
    have : (bform Q₂).compl₁₂ (φ : V →ₗ[K] V₂) (φ : V →ₗ[K] V₂) = bform Q := by
      refine LinearMap.BilinForm.ext_basis b fun i j => ?_
      simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe]
      rw [hb, chainBasis_apply, chainBasis_apply, hφpow, hφpow,
        bform_chain_normal hN₂ hk₂ hw'3 _ _,
        bform_chain_normal hN hk hv3 _ _, hw'b, ha2]
    intro x y
    exact LinearMap.congr_fun₂ this x y
  refine ⟨⟨φ, fun x => ?_⟩, fun x => ?_⟩
  · rw [← QuadraticMap.associated_eq_self_apply K Q₂, ← QuadraticMap.associated_eq_self_apply K Q]
    exact hφb x x
  · change φ (N x) = N₂ (φ x)
    have : (φ : V →ₗ[K] V₂) ∘ₗ N = N₂ ∘ₗ (φ : V →ₗ[K] V₂) := by
      refine b.ext fun i => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hb, chainBasis_apply, ← mul_apply_eq_comp, ← pow_succ', hφpow, hφpow,
        ← mul_apply_eq_comp, ← pow_succ']
    exact LinearMap.congr_fun this x

/-- **Single-block nilpotent skew maps are `SO(V)`-conjugate**: as
`exists_isometryEquiv_conj_of_pow_ne_zero` on one space, corrected by `−1` (central, determinant
`−1` in odd dimension). -/
theorem exists_isometry_det_one_conj_of_pow_ne_zero {Q : QuadraticForm K V} (hQ : IsNondeg Q)
    {k : ℕ} (hdim : finrank K V = 2 * k + 1) {N N' : Module.End K V}
    (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w))
    (hN' : ∀ u w, bform Q (N' u) w = -bform Q u (N' w))
    (hn : IsNilpotent N) (hn' : IsNilpotent N') (hp : N ^ (2 * k) ≠ 0) (hp' : N' ^ (2 * k) ≠ 0) :
    ∃ g : Q.IsometryEquiv Q, LinearMap.det (g.toLinearEquiv : V →ₗ[K] V) = 1 ∧
      ∀ x, g (N x) = N' (g x) := by
  obtain ⟨φ, hφ⟩ := exists_isometryEquiv_conj_of_pow_ne_zero hQ (QuadraticMap.IsometryEquiv.refl Q)
    hdim hN hN' hn hn' hp hp'
  rcases det_isometryEquiv_eq_one_or hQ φ with h | h
  · exact ⟨φ, h, hφ⟩
  · set ng := TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q
      (QuadraticMap.negOrthogonal Q)
    refine ⟨φ.trans ng, ?_, fun x => ?_⟩
    · have hneg : (ng.toLinearEquiv : V →ₗ[K] V) = (-1 : K) • LinearMap.id := by
        ext x; simp [ng]
      change LinearMap.det ((ng.toLinearEquiv : V →ₗ[K] V) ∘ₗ
        (φ.toLinearEquiv : V →ₗ[K] V)) = 1
      rw [LinearMap.det_comp, hneg, LinearMap.det_smul, LinearMap.det_id, h, hdim]
      rw [pow_succ, pow_mul]
      simp
    · change -(φ (N x)) = N' (-(φ x))
      rw [hφ, map_neg]

end Iso

section OrbitNu

variable {F : Type*} [NontriviallyNormedField F] [LocalField F]
variable {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W] {Q : QuadraticForm F W}

/-- The data of `IsInOrbitNu Q ⊤ ν N` (`W = F d₀ ⊥ U₁`, `U₁ = F e ⊥ S`), with the consequences of
nondegeneracy and the dimension count. -/
theorem isInOrbitNu_top_data (hQ : IsNondeg Q) {k : ℕ} (hdim : finrank F W = 2 * k + 2) {ν : F}
    (hν : ν ≠ 0) {N : Module.End F W} (h : IsInOrbitNu Q ⊤ ν N) :
    ∃ (d₀ : W) (U₁ : Submodule F W) (e : W),
      Q d₀ ≠ 0 ∧ (∀ u ∈ U₁, bform Q d₀ u = 0) ∧ (F ∙ d₀) ⊔ U₁ = ⊤ ∧ N d₀ = 0 ∧
      (∀ u ∈ U₁, N u ∈ U₁) ∧ (∃ u ∈ U₁, (N ^ (2 * k)) u ≠ 0) ∧
      IsNondeg (Q.comp U₁.subtype) ∧ finrank F U₁ = 2 * k + 1 ∧
      e ∈ U₁ ∧ Q e = ν ∧ IsSplitQF (Q.comp (U₁ ⊓ (bform Q).orthogonal (F ∙ e)).subtype) ∧
      IsNondeg (Q.comp (U₁ ⊓ (bform Q).orthogonal (F ∙ e)).subtype) ∧
      finrank F ↥(U₁ ⊓ (bform Q).orthogonal (F ∙ e)) = 2 * k := by
  obtain ⟨d₀, U₁, -, hd, -, horth, hspan, hNd, hNU, ⟨u, hu, hpow⟩, e, he, hQe, hsplit⟩ := h
  have hd0 : d₀ ≠ 0 := fun h0 => hd (by rw [h0, QuadraticMap.map_zero])
  have hee : bform Q d₀ d₀ = Q d₀ := QuadraticMap.associated_eq_self_apply F Q d₀
  have hdisj : Disjoint (F ∙ d₀) U₁ := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have := horth _ hx'
    rw [map_smul, hee, smul_eq_mul] at this
    rw [(mul_eq_zero.1 this).resolve_right hd, zero_smul]
  have hdimU : finrank F U₁ = 2 * k + 1 := by
    have := finrank_sup_of_disjoint hdisj
    rw [hspan, finrank_top, _root_.finrank_span_singleton hd0, hdim] at this
    omega
  have hU₁ : IsNondeg (Q.comp U₁.subtype) := by
    refine isNondeg_comp_subtype (U' := F ∙ d₀) (fun a ha b hb => ?_) hQ
      (IsCompl.of_eq hdisj.symm.eq_bot (by rw [sup_comm]; exact hspan))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    rw [map_smul, QuadraticMap.associated_isSymm F Q a d₀, horth a ha, smul_zero]
  have hQe0 : Q e ≠ 0 := by rw [hQe]; exact hν
  have he0 : e ≠ 0 := fun h0 => hQe0 (by rw [h0, QuadraticMap.map_zero])
  obtain ⟨hS1, hS2, hS3⟩ := span_sup_inf_orthogonal (Q := Q) he hQe0
  have hSnd : IsNondeg (Q.comp (U₁ ⊓ (bform Q).orthogonal (F ∙ e)).subtype) := by
    refine isNondeg_comp_of_sup (radical_free_of_isNondeg hU₁) (by rw [sup_comm]; exact hS1)
      fun a ha b hb => ?_
    rw [QuadraticMap.associated_isSymm F Q a b]
    exact hS3 b hb a ha
  have hSdim : finrank F ↥(U₁ ⊓ (bform Q).orthogonal (F ∙ e)) = 2 * k := by
    have := finrank_sup_of_disjoint hS2
    rw [hS1, _root_.finrank_span_singleton he0, hdimU] at this
    omega
  refine ⟨d₀, U₁, e, hd, horth, hspan, hNd, hNU, ⟨u, hu, ?_⟩, hU₁, hdimU, he, hQe, hsplit, hSnd,
    hSdim⟩
  rwa [hdimU, show 2 * k + 1 - 1 = 2 * k by omega] at hpow

/-- **The orbit `O_ν` is a single `SO(W)`-orbit** (Waldspurger 2010 §7.1; Luo §2.1): on a
nondegenerate `W` of dimension `2k + 2`, two nilpotent skew maps in `O_ν` (`IsInOrbitNu Q ⊤ ν`) are
conjugate under `SO(W)`.  Both `U₁ = F e ⊥ S` are `⟨ν⟩ ⊥ H^k`; the single blocks on `U₁, U₁'` are
conjugate by an isometry (`exists_isometryEquiv_conj_of_pow_ne_zero`), which extends to `W`
(Witt) and then carries `d₀` to a multiple of `d₀'`; the reflection in `d₀'` commutes with `N'`
and corrects the determinant to `1`. -/
theorem exists_isometry_det_one_conj_of_isInOrbitNu (hQ : IsNondeg Q) {k : ℕ}
    (hdim : finrank F W = 2 * k + 2) {ν : F} (hν : ν ≠ 0) {N N' : Module.End F W}
    (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w))
    (hN' : ∀ u w, bform Q (N' u) w = -bform Q u (N' w))
    (hn : IsNilpotent N) (hn' : IsNilpotent N') (h : IsInOrbitNu Q ⊤ ν N)
    (h' : IsInOrbitNu Q ⊤ ν N') :
    ∃ g : Q.IsometryEquiv Q, LinearMap.det (g.toLinearEquiv : W →ₗ[F] W) = 1 ∧
      ∀ x, g (N x) = N' (g x) := by
  classical
  obtain ⟨d₀, U₁, e, hd, horth, hspan, hNd, hNU, ⟨u, hu, hpow⟩, hU₁, hdimU, he, hQe, hsplit,
    hSnd, hSdim⟩ := isInOrbitNu_top_data hQ hdim hν h
  obtain ⟨d₀', U₁', e', hd', horth', hspan', hNd', hNU', ⟨u', hu', hpow'⟩, hU₁', hdimU', he', hQe',
    hsplit', hSnd', hSdim'⟩ := isInOrbitNu_top_data hQ hdim hν h'
  -- `U₁ ≅ U₁'`
  have hQe0 : Q e ≠ 0 := by rw [hQe]; exact hν
  have hQe0' : Q e' ≠ 0 := by rw [hQe']; exact hν
  have he0 : e ≠ 0 := fun h0 => hQe0 (by rw [h0, QuadraticMap.map_zero])
  have he0' : e' ≠ 0 := fun h0 => hQe0' (by rw [h0, QuadraticMap.map_zero])
  obtain ⟨hS1, hS2, hS3⟩ := span_sup_inf_orthogonal (Q := Q) he hQe0
  obtain ⟨hS1', hS2', hS3'⟩ := span_sup_inf_orthogonal (Q := Q) he' hQe0'
  obtain ⟨J⟩ := nonempty_isometryEquiv_of_split hSnd hSnd' hsplit hsplit' (hSdim.trans hSdim'.symm)
    ⟨k, by rw [hSdim]; ring⟩
  let I : (Q.comp U₁.subtype).IsometryEquiv (Q.comp U₁'.subtype) :=
    ((isoOfEq hS1.symm).trans (orthSupIso hS2 hS3).symm).trans
      ((((lineIso he0 he0' (hQe.trans hQe'.symm)).prod J).trans (orthSupIso hS2' hS3')).trans
        (isoOfEq hS1'))
  -- the single blocks on `U₁, U₁'`
  have hpU : (N.restrict hNU) ^ (2 * k) ≠ 0 := fun h0 => hpow (by
    have := LinearMap.congr_fun h0 ⟨u, hu⟩
    rw [Module.End.pow_restrict, LinearMap.restrict_apply] at this
    exact congrArg Subtype.val this)
  have hpU' : (N'.restrict hNU') ^ (2 * k) ≠ 0 := fun h0 => hpow' (by
    have := LinearMap.congr_fun h0 ⟨u', hu'⟩
    rw [Module.End.pow_restrict, LinearMap.restrict_apply] at this
    exact congrArg Subtype.val this)
  obtain ⟨φ, hφ⟩ := exists_isometryEquiv_conj_of_pow_ne_zero hU₁ I hdimU (skew_restrict hN hNU)
    (skew_restrict hN' hNU') (Module.End.isNilpotent.restrict hNU hn)
    (Module.End.isNilpotent.restrict hNU' hn') hpU hpU'
  -- extend to `W` (Witt)
  let φ' : (Q.restrict U₁).IsometryEquiv (Q.restrict U₁') :=
    { toLinearEquiv := φ.toLinearEquiv, map_app' := φ.map_app }
  obtain ⟨g, hg⟩ := QuadraticMap.IsometryEquiv.exists_extension φ'
    ((isNondeg_iff_nondegenerate _).1 hU₁)
  have hgU : ∀ x : U₁, g x = φ x := hg
  have hgb : ∀ x y, bform Q (g x) (g y) = bform Q x y := fun x y => bform_isometry g.toIsometry x y
  -- `g d₀ ∈ F d₀'`, so `N' (g d₀) = 0`
  have hgd : N' (g d₀) = 0 := by
    have hmem : g d₀ ∈ (F ∙ d₀') ⊔ U₁' := by rw [hspan']; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
    have hb0 : b = 0 := by
      refine radical_free_of_isNondeg hU₁' b hb fun y hy => ?_
      obtain ⟨z, hz⟩ := φ.toLinearEquiv.surjective ⟨y, hy⟩
      have hy' : y = g z := by rw [hgU]; exact (congrArg Subtype.val hz).symm
      have h1 : bform Q (g d₀) y = 0 := by
        rw [hy', hgb, horth _ z.2]
      have h2 : bform Q a y = 0 := by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
        rw [LinearMap.map_smul₂, horth' _ hy, smul_zero]
      rw [← hab, map_add, LinearMap.add_apply, h2, zero_add] at h1
      exact h1
    rw [← hab, hb0, add_zero]
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    rw [map_smul, hNd', smul_zero]
  have hconj : ∀ x, g (N x) = N' (g x) := by
    intro x
    have hmem : x ∈ (F ∙ d₀) ⊔ U₁ := by rw [hspan]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    have h1 : g (N b) = N' (g b) := by
      have e1 := hgU ⟨N b, hNU b hb⟩
      have e2 := hgU ⟨b, hb⟩
      simp only at e1 e2
      rw [e1, e2]
      exact congrArg Subtype.val (hφ ⟨b, hb⟩)
    simp only [map_add, map_smul, hNd, smul_zero, zero_add, hgd, h1]
  rcases det_isometryEquiv_eq_one_or hQ g with hdet | hdet
  · exact ⟨g, hdet, hconj⟩
  -- correct the determinant by the reflection in `d₀'`
  have : Invertible (Q d₀') := invertibleOfNonzero hd'
  set r := TauCeti.QuadraticMap.reflection Q d₀'
  have hr : ∀ y, r y = y - (⅟(Q d₀') * QuadraticMap.polar Q d₀' y) • d₀' :=
    TauCeti.QuadraticMap.reflection_apply Q d₀'
  have hrQ : ∀ y, Q (r y) = Q y :=
    TauCeti.QuadraticMap.reflection_mem_orthogonalGroup (Q := Q) (v := d₀')
  let R : Q.IsometryEquiv Q := ⟨r, hrQ⟩
  refine ⟨g.trans R, ?_, fun x => ?_⟩
  · have hdr : LinearMap.det (r : W →ₗ[F] W) = -1 := by
      rw [← LinearEquiv.coe_det, TauCeti.QuadraticMap.det_reflection, Units.val_neg, Units.val_one]
    change LinearMap.det ((r : W →ₗ[F] W) ∘ₗ (g.toLinearEquiv : W →ₗ[F] W)) = 1
    rw [LinearMap.det_comp, hdr, hdet]
    ring
  · change r (g (N x)) = N' (r (g x))
    rw [hr, hr, hconj, map_sub, map_smul, hNd', smul_zero, sub_zero, polar_eq_two_mul_bform,
      QuadraticMap.associated_isSymm F Q d₀' (N' (g x)), hN', hNd', map_zero, neg_zero, mul_zero,
      mul_zero, zero_smul, sub_zero]

end OrbitNu

section Extend

variable {Q : QuadraticForm K V} {A B : Submodule K V}

/-- An isometry of `A` extended by the identity on an orthogonal complement `B`. -/
def extendById (hc : IsCompl A B) (horth : ∀ a ∈ A, ∀ b ∈ B, bform Q a b = 0)
    (f : (Q.comp A.subtype).IsometryEquiv (Q.comp A.subtype)) : Q.IsometryEquiv Q :=
  ((QuadClassify.orthIso hc horth).symm.trans
    (f.prod (QuadraticMap.IsometryEquiv.refl _))).trans (QuadClassify.orthIso hc horth)

theorem extendById_apply_left (hc : IsCompl A B) (horth : ∀ a ∈ A, ∀ b ∈ B, bform Q a b = 0)
    (f : (Q.comp A.subtype).IsometryEquiv (Q.comp A.subtype)) (a : A) :
    extendById hc horth f a = f a := by
  change ((Submodule.prodEquivOfIsCompl A B hc) ((f.prod (QuadraticMap.IsometryEquiv.refl _))
    ((Submodule.prodEquivOfIsCompl A B hc).symm a)) : V) = f a
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
  change ((f a : A) : V) + ((0 : B) : V) = f a
  rw [Submodule.coe_zero, add_zero]

theorem extendById_apply_right (hc : IsCompl A B) (horth : ∀ a ∈ A, ∀ b ∈ B, bform Q a b = 0)
    (f : (Q.comp A.subtype).IsometryEquiv (Q.comp A.subtype)) (b : B) :
    extendById hc horth f b = b := by
  change ((Submodule.prodEquivOfIsCompl A B hc) ((f.prod (QuadraticMap.IsometryEquiv.refl _))
    ((Submodule.prodEquivOfIsCompl A B hc).symm b)) : V) = b
  rw [Submodule.prodEquivOfIsCompl_symm_apply_right]
  change ((f 0 : A) : V) + ((b : B) : V) = b
  rw [map_zero, Submodule.coe_zero, zero_add]

theorem det_extendById [FiniteDimensional K V] (hc : IsCompl A B)
    (horth : ∀ a ∈ A, ∀ b ∈ B, bform Q a b = 0)
    (f : (Q.comp A.subtype).IsometryEquiv (Q.comp A.subtype)) :
    LinearMap.det ((extendById hc horth f).toLinearEquiv : V →ₗ[K] V) =
      LinearMap.det (f.toLinearEquiv : A →ₗ[K] A) := by
  set e := Submodule.prodEquivOfIsCompl A B hc
  have : ((extendById hc horth f).toLinearEquiv : V →ₗ[K] V) =
      (e : (A × B) →ₗ[K] V) ∘ₗ ((f.toLinearEquiv : A →ₗ[K] A).prodMap LinearMap.id) ∘ₗ
        (e.symm : V →ₗ[K] (A × B)) := by
    ext x
    rfl
  rw [this, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

/-- **Single blocks on a subspace**: if `V = U ⊥ B`, `dim U = 2k + 1`, and `N, N'` are nilpotent
skew, preserve `U`, and have `N^{2k}, N'^{2k} ≠ 0` on `U`, some `g ∈ SO(V)` fixing `B` pointwise
has `g N = N' g` on `U`. -/
theorem exists_isometry_det_one_conj_of_pow_ne_zero_sub [FiniteDimensional K V] (hQ : IsNondeg Q) {U B : Submodule K V}
    (hc : IsCompl U B) (horth : ∀ a ∈ U, ∀ b ∈ B, bform Q a b = 0) {k : ℕ}
    (hdim : finrank K U = 2 * k + 1) {N N' : Module.End K V}
    (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w))
    (hN' : ∀ u w, bform Q (N' u) w = -bform Q u (N' w))
    (hn : IsNilpotent N) (hn' : IsNilpotent N') (hNU : ∀ u ∈ U, N u ∈ U)
    (hNU' : ∀ u ∈ U, N' u ∈ U) (hp : N.restrict hNU ^ (2 * k) ≠ 0)
    (hp' : N'.restrict hNU' ^ (2 * k) ≠ 0) :
    ∃ g : Q.IsometryEquiv Q, LinearMap.det (g.toLinearEquiv : V →ₗ[K] V) = 1 ∧
      (∀ b ∈ B, g b = b) ∧ ∀ u ∈ U, g (N u) = N' (g u) := by
  have hU : IsNondeg (Q.comp U.subtype) := isNondeg_comp_subtype horth hQ hc
  obtain ⟨f, hf1, hf2⟩ := exists_isometry_det_one_conj_of_pow_ne_zero hU hdim
    (skew_restrict hN hNU) (skew_restrict hN' hNU') (Module.End.isNilpotent.restrict hNU hn)
    (Module.End.isNilpotent.restrict hNU' hn') hp hp'
  refine ⟨extendById hc horth f, by rw [det_extendById, hf1],
    fun b hb => extendById_apply_right hc horth f ⟨b, hb⟩, fun u hu => ?_⟩
  have h1 := extendById_apply_left hc horth f ⟨N u, hNU u hu⟩
  have h2 := extendById_apply_left hc horth f ⟨u, hu⟩
  simp only at h1 h2
  rw [h1, h2]
  exact congrArg Subtype.val (hf2 ⟨u, hu⟩)

end Extend

section Sub

variable {F : Type*} [NontriviallyNormedField F] [LocalField F]
variable {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W] {Q : QuadraticForm F W}

/-- `IsInOrbitNu Q U ν N` passes to `U` itself: `IsInOrbitNu (Q|_U) ⊤ ν (N|_U)`. -/
theorem isInOrbitNu_restrict {U : Submodule F W} {ν : F} {N : Module.End F W}
    (hNU : ∀ u ∈ U, N u ∈ U) (h : IsInOrbitNu Q U ν N) :
    IsInOrbitNu (Q.comp U.subtype) ⊤ ν (N.restrict hNU) := by
  classical
  obtain ⟨d₀, U₁, hd₀U, hd, hU₁U, horth, hspan, hNd, hNU₁, ⟨u, hu, hpow⟩, e, he, hQe, hsplit⟩ := h
  set U₁' := U₁.comap U.subtype
  have hfin : finrank F U₁' = finrank F U₁ := (Submodule.comapSubtypeEquivOfLe hU₁U).finrank_eq
  -- the split part, transported
  set e' : U := ⟨e, hU₁U he⟩
  have hmap : (U₁' ⊓ (bform (Q.comp U.subtype)).orthogonal (F ∙ e')).map U.subtype =
      U₁ ⊓ (bform Q).orthogonal (F ∙ e) := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_inf, mem_orthogonal_span_singleton,
      bform_comp_subtype, Submodule.subtype_apply]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨hy1, hy2⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨⟨x, hU₁U hx1⟩, ⟨hx1, hx2⟩, rfl⟩
  let J : ((Q.comp U.subtype).comp
      (U₁' ⊓ (bform (Q.comp U.subtype)).orthogonal (F ∙ e')).subtype).IsometryEquiv
      (Q.comp (U₁ ⊓ (bform Q).orthogonal (F ∙ e)).subtype) :=
    { toLinearEquiv := (Submodule.equivMapOfInjective _ U.injective_subtype _).trans
        (LinearEquiv.ofEq _ _ hmap)
      map_app' := fun _ => rfl }
  refine ⟨⟨d₀, hd₀U⟩, U₁', trivial, hd, le_top, fun w hw => ?_, ?_, Subtype.ext hNd,
    fun w hw => hNU₁ _ hw, ⟨⟨u, hU₁U hu⟩, hu, ?_⟩, e', he, hQe, ?_⟩
  · rw [bform_comp_subtype]; exact horth _ hw
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    rw [← hspan] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    refine Submodule.mem_sup.2 ⟨c • ⟨d₀, hd₀U⟩,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ⟨b, hU₁U hb⟩, hb, rfl⟩
  · rw [hfin]
    intro h0
    apply hpow
    rw [Module.End.pow_restrict, LinearMap.restrict_apply] at h0
    exact congrArg Subtype.val h0
  · unfold IsSplitQF at hsplit ⊢
    rw [J.toLinearEquiv.finrank_eq, QuadClassify.wittIndex_eq_of_isometryEquiv J]
    exact hsplit

omit [FiniteDimensional F W] in
/-- `N` preserves `U` when `IsInOrbitNu Q U ν N`. -/
theorem mapsTo_of_isInOrbitNu {U : Submodule F W} {ν : F} {N : Module.End F W}
    (h : IsInOrbitNu Q U ν N) : ∀ u ∈ U, N u ∈ U := by
  obtain ⟨d₀, U₁, -, -, hU₁U, -, hspan, hNd, hNU₁, -⟩ := h
  intro x hx
  rw [← hspan] at hx ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [map_add, map_smul, hNd, smul_zero, zero_add]
  exact Submodule.mem_sup_right (hNU₁ b hb)

/-- **`O_ν` on a subspace**: if `W = U ⊥ B` and `N, N' ∈ O_ν(U)` (nilpotent skew on `W`), some
`g ∈ SO(W)` fixing `B` pointwise has `g N = N' g` on `U`. -/
theorem exists_isometry_det_one_conj_of_isInOrbitNu_sub (hQ : IsNondeg Q) {U B : Submodule F W}
    (hc : IsCompl U B) (horth : ∀ a ∈ U, ∀ b ∈ B, bform Q a b = 0) {k : ℕ}
    (hdim : finrank F U = 2 * k + 2) {ν : F} (hν : ν ≠ 0) {N N' : Module.End F W}
    (hN : ∀ u w, bform Q (N u) w = -bform Q u (N w))
    (hN' : ∀ u w, bform Q (N' u) w = -bform Q u (N' w))
    (hn : IsNilpotent N) (hn' : IsNilpotent N') (h : IsInOrbitNu Q U ν N)
    (h' : IsInOrbitNu Q U ν N') :
    ∃ g : Q.IsometryEquiv Q, LinearMap.det (g.toLinearEquiv : W →ₗ[F] W) = 1 ∧
      (∀ b ∈ B, g b = b) ∧ ∀ u ∈ U, g (N u) = N' (g u) := by
  have hU : IsNondeg (Q.comp U.subtype) := isNondeg_comp_subtype horth hQ hc
  have hNU := mapsTo_of_isInOrbitNu h
  have hNU' := mapsTo_of_isInOrbitNu h'
  obtain ⟨f, hf1, hf2⟩ := exists_isometry_det_one_conj_of_isInOrbitNu hU hdim hν
    (skew_restrict hN hNU) (skew_restrict hN' hNU') (Module.End.isNilpotent.restrict hNU hn)
    (Module.End.isNilpotent.restrict hNU' hn') (isInOrbitNu_restrict hNU h)
    (isInOrbitNu_restrict hNU' h')
  refine ⟨extendById hc horth f, by rw [det_extendById, hf1],
    fun b hb => extendById_apply_right hc horth f ⟨b, hb⟩, fun u hu => ?_⟩
  have h1 := extendById_apply_left hc horth f ⟨N u, hNU u hu⟩
  have h2 := extendById_apply_left hc horth f ⟨u, hu⟩
  simp only at h1 h2
  rw [h1, h2]
  exact congrArg Subtype.val (hf2 ⟨u, hu⟩)

/-- One direction of `isInOrbitNu_conj_iff`. -/
theorem isInOrbitNu_conj_of (σ : Q.IsometryEquiv Q) {U : Submodule F W} {ν : F}
    {N : Module.End F W} (h : IsInOrbitNu Q U ν N) :
    IsInOrbitNu Q (U.map (σ.toLinearEquiv : W →ₗ[F] W)) ν (σ.toLinearEquiv.conj N) := by
  set τ := σ.toLinearEquiv
  obtain ⟨d₀, U₁, h1, h2, h3, h4, h5, h6, h7, ⟨u, hu, hu'⟩, e, he, hQe, hsplit⟩ := h
  have hσ : ∀ v, Q (τ v) = Q v := fun v => σ.map_app v
  have hb : ∀ a c, bform Q (τ a) (τ c) = bform Q a c := fun a c => by
    simp only [bform, QuadraticMap.associated_apply]
    rw [← map_add, hσ, hσ, hσ]
  have hconj : ∀ v, τ.conj N v = τ (N (τ.symm v)) := fun v => rfl
  have hpow : ∀ k : ℕ, ∀ v, (τ.conj N ^ k) v = τ ((N ^ k) (τ.symm v)) := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih => intro v; rw [pow_succ, mul_apply_eq_comp, ih, hconj, pow_succ,
        mul_apply_eq_comp, LinearEquiv.symm_apply_apply]
  refine ⟨τ d₀, U₁.map (τ : W →ₗ[F] W), ⟨d₀, h1, rfl⟩, by rwa [hσ], Submodule.map_mono h3,
    ?_, ?_, ?_, ?_, ⟨τ u, ⟨u, hu, rfl⟩, ?_⟩, τ e, ⟨e, he, rfl⟩, by rw [hσ, hQe], ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [LinearEquiv.coe_coe, hb]
    exact h4 w hw
  · rw [← h5, Submodule.map_sup, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]
  · rw [hconj, LinearEquiv.symm_apply_apply, h6, map_zero]
  · rintro _ ⟨w, hw, rfl⟩
    rw [LinearEquiv.coe_coe, hconj, LinearEquiv.symm_apply_apply]
    exact ⟨_, h7 w hw, rfl⟩
  · rw [LinearEquiv.finrank_map_eq, hpow, LinearEquiv.symm_apply_apply]
    exact fun h0 => hu' (τ.injective (by rw [h0, map_zero]))
  · set S := U₁ ⊓ (bform Q).orthogonal (F ∙ e)
    have hS : U₁.map (τ : W →ₗ[F] W) ⊓ (bform Q).orthogonal (F ∙ τ e) =
        S.map (τ : W →ₗ[F] W) := by
      ext x
      simp only [Submodule.mem_inf, S, Submodule.mem_map_equiv, mem_orthogonal_span_singleton]
      rw [← hb e (τ.symm x), LinearEquiv.apply_symm_apply]
    rw [hS]
    let iso : (Q.comp S.subtype).IsometryEquiv (Q.comp (S.map (τ : W →ₗ[F] W)).subtype) :=
      { toLinearEquiv := τ.submoduleMap S
        map_app' := fun v => hσ v }
    unfold IsSplitQF at hsplit ⊢
    rw [← LinearEquiv.finrank_eq iso.toLinearEquiv,
      ← QuadClassify.wittIndex_eq_of_isometryEquiv iso]
    exact hsplit

/-- **Luo's orbit `O_ν` is intrinsic**: an isometry `σ` of `Q` carries `N ∈ O_ν` on `U` to
`σ N σ⁻¹ ∈ O_ν` on `σ U`, and conversely. -/
theorem isInOrbitNu_conj_iff (σ : Q.IsometryEquiv Q) {U : Submodule F W} {ν : F}
    {N : Module.End F W} :
    IsInOrbitNu Q (U.map (σ.toLinearEquiv : W →ₗ[F] W)) ν (σ.toLinearEquiv.conj N) ↔
      IsInOrbitNu Q U ν N := by
  refine ⟨fun h => ?_, isInOrbitNu_conj_of σ⟩
  have := isInOrbitNu_conj_of σ.symm h
  have e1 : σ.symm.toLinearEquiv = σ.toLinearEquiv.symm := rfl
  rwa [e1, ← Submodule.map_comp, show ((σ.toLinearEquiv.symm : W →ₗ[F] W) ∘ₗ
      (σ.toLinearEquiv : W →ₗ[F] W)) = LinearMap.id from by ext; simp, Submodule.map_id,
    show σ.toLinearEquiv.symm.conj (σ.toLinearEquiv.conj N) = N from by
      ext v; simp [LinearEquiv.conj_apply]] at this

section Map

variable {W₂ : Type*} [AddCommGroup W₂] [Module F W₂] [FiniteDimensional F W₂]
  {Q₂ : QuadraticForm F W₂}

omit [FiniteDimensional F W] [FiniteDimensional F W₂] in
/-- An isometric embedding carries `U₁ ∩ (F e)^⊥` onto `σ U₁ ∩ (F σ e)^⊥`. -/
theorem map_inf_orthogonal_span_singleton (σ : Q →qᵢ Q₂) (U₁ : Submodule F W) (e : W) :
    U₁.map σ.toLinearMap ⊓ (bform Q₂).orthogonal (F ∙ σ e) =
      (U₁ ⊓ (bform Q).orthogonal (F ∙ e)).map σ.toLinearMap := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_map, mem_orthogonal_span_singleton]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    exact ⟨y, ⟨hy, by rwa [QuadraticMap.Isometry.coe_toLinearMap, bform_isometry] at hx⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, by rwa [QuadraticMap.Isometry.coe_toLinearMap, bform_isometry]⟩

omit [FiniteDimensional F W₂] in
/-- Splitness of the form on a subspace is preserved by an isometric embedding. -/
theorem isSplitQF_map_iff (σ : Q →qᵢ Q₂) (hσ : Function.Injective σ) (S : Submodule F W) :
    IsSplitQF (Q₂.comp (S.map σ.toLinearMap).subtype) ↔ IsSplitQF (Q.comp S.subtype) := by
  let iso : (Q.comp S.subtype).IsometryEquiv (Q₂.comp (S.map σ.toLinearMap).subtype) :=
    { toLinearEquiv := Submodule.equivMapOfInjective σ.toLinearMap hσ S
      map_app' := fun v => σ.map_app v }
  unfold IsSplitQF
  rw [← LinearEquiv.finrank_eq iso.toLinearEquiv,
    ← QuadClassify.wittIndex_eq_of_isometryEquiv iso]

omit [LocalField F] [FiniteDimensional F W] [FiniteDimensional F W₂] in
/-- Powers of intertwined endomorphisms on an invariant subspace. -/
theorem pow_apply_of_intertwine (σ : Q →qᵢ Q₂) {U₁ : Submodule F W} {N : Module.End F W}
    {N₂ : Module.End F W₂} (hN : ∀ u ∈ U₁, σ (N u) = N₂ (σ u)) (hU₁ : ∀ u ∈ U₁, N u ∈ U₁)
    (k : ℕ) {v : W} (hv : v ∈ U₁) : (N₂ ^ k) (σ v) = σ ((N ^ k) v) ∧ (N ^ k) v ∈ U₁ := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    obtain ⟨e1, e2⟩ := ih
    rw [pow_succ', mul_apply_eq_comp, e1, ← hN _ e2, pow_succ', mul_apply_eq_comp]
    exact ⟨rfl, hU₁ _ e2⟩

omit [FiniteDimensional F W₂] in
/-- One direction of `isInOrbitNu_map_iff`. -/
theorem isInOrbitNu_map_of (σ : Q →qᵢ Q₂) (hσ : Function.Injective σ) {U : Submodule F W}
    {ν : F} {N : Module.End F W} {N₂ : Module.End F W₂} (hN : ∀ u ∈ U, σ (N u) = N₂ (σ u))
    (h : IsInOrbitNu Q U ν N) : IsInOrbitNu Q₂ (U.map σ.toLinearMap) ν N₂ := by
  obtain ⟨d₀, U₁, h1, h2, h3, h4, h5, h6, h7, ⟨u, hu, hu'⟩, e, he, hQe, hsplit⟩ := h
  have hN₁ : ∀ v ∈ U₁, σ (N v) = N₂ (σ v) := fun v hv => hN v (h3 hv)
  refine ⟨σ d₀, U₁.map σ.toLinearMap, ⟨d₀, h1, rfl⟩, by rwa [σ.map_app],
    Submodule.map_mono h3, ?_, ?_, ?_, ?_, ⟨σ u, ⟨u, hu, rfl⟩, ?_⟩, σ e, ⟨e, he, rfl⟩,
    by rw [σ.map_app, hQe], ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [QuadraticMap.Isometry.coe_toLinearMap, bform_isometry]
    exact h4 w hw
  · rw [← h5, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
    rfl
  · rw [← hN d₀ h1, h6, map_zero]
  · rintro _ ⟨w, hw, rfl⟩
    rw [QuadraticMap.Isometry.coe_toLinearMap, ← hN₁ w hw]
    exact ⟨_, h7 w hw, rfl⟩
  · rw [← (Submodule.equivMapOfInjective σ.toLinearMap hσ U₁).finrank_eq,
      (pow_apply_of_intertwine σ hN₁ h7 _ hu).1]
    exact fun h0 => hu' (hσ (by rw [h0, map_zero]))
  · rw [map_inf_orthogonal_span_singleton, isSplitQF_map_iff σ hσ]
    exact hsplit

/-- **Luo's orbit `O_ν` is transported by isometric embeddings**: for `σ : W ↪ W₂` isometric and
`N₂ σ = σ N` on `U`, `N₂ ∈ O_ν` on `σ U` iff `N ∈ O_ν` on `U` (`IsInOrbitNu` only sees `N` and the
form on `U`). -/
theorem isInOrbitNu_map_iff (σ : Q →qᵢ Q₂) (hσ : Function.Injective σ) {U : Submodule F W}
    {ν : F} {N : Module.End F W} {N₂ : Module.End F W₂} (hN : ∀ u ∈ U, σ (N u) = N₂ (σ u)) :
    IsInOrbitNu Q₂ (U.map σ.toLinearMap) ν N₂ ↔ IsInOrbitNu Q U ν N := by
  refine ⟨fun h => ?_, isInOrbitNu_map_of σ hσ hN⟩
  obtain ⟨d₀', U₁', ⟨d₀, h1, rfl⟩, h2, h3, h4, h5, h6, h7, ⟨u', hu, hu'⟩, e', he, hQe, hsplit⟩ :=
    h
  change Q₂ (σ d₀) ≠ 0 at h2
  change ∀ u ∈ U₁', bform Q₂ (σ d₀) u = 0 at h4
  change N₂ (σ d₀) = 0 at h6
  set U₁ := U₁'.comap σ.toLinearMap
  have hU₁ : U₁.map σ.toLinearMap = U₁' :=
    Submodule.map_comap_eq_of_le (h3.trans (LinearMap.map_le_range (f := σ.toLinearMap)))
  have hU₁U : U₁ ≤ U := fun v hv => by
    obtain ⟨w, hw, hwv⟩ := h3 hv
    rwa [← hσ hwv]
  have h7' : ∀ v ∈ U₁, N v ∈ U₁ := fun v hv => by
    change σ (N v) ∈ U₁'
    rw [hN v (hU₁U hv)]
    exact h7 _ hv
  have hN₁ : ∀ v ∈ U₁, σ (N v) = N₂ (σ v) := fun v hv => hN v (hU₁U hv)
  rw [← hU₁] at hu he hsplit h4 hu'
  obtain ⟨u, hu, rfl⟩ := hu
  obtain ⟨e, he, rfl⟩ := he
  change Q₂ (σ e) = ν at hQe
  refine ⟨d₀, U₁, h1, by rwa [σ.map_app] at h2, hU₁U, fun w hw => ?_, ?_, ?_, h7', ⟨u, hu, ?_⟩,
    e, he, by rwa [σ.map_app] at hQe, ?_⟩
  · rw [← bform_isometry σ]
    exact h4 _ ⟨w, hw, rfl⟩
  · apply Submodule.map_injective_of_injective (f := σ.toLinearMap) hσ
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, hU₁, ← h5]
  · apply hσ
    rw [hN d₀ h1, h6, map_zero]
  · rw [← (Submodule.equivMapOfInjective σ.toLinearMap hσ U₁).finrank_eq] at hu'
    change (N₂ ^ (finrank F U₁ - 1)) (σ u) ≠ 0 at hu'
    rw [(pow_apply_of_intertwine σ hN₁ h7' _ hu).1] at hu'
    exact fun h0 => hu' (by rw [h0, map_zero])
  · rwa [show σ.toLinearMap e = σ e from rfl, map_inf_orthogonal_span_singleton,
      isSplitQF_map_iff σ hσ] at hsplit

end Map

omit [FiniteDimensional F W] in
/-- `IsInOrbitNu` only sees the square class of `ν`: `O_{c²ν} = O_ν` for `c ≠ 0`
(`isInOrbitNu_mul_sq` both ways). -/
theorem isInOrbitNu_mul_sq_iff {U : Submodule F W} {ν c : F} (hc : c ≠ 0) {N : Module.End F W} :
    IsInOrbitNu Q U (c ^ 2 * ν) N ↔ IsInOrbitNu Q U ν N := by
  refine ⟨fun h => ?_, isInOrbitNu_mul_sq hc⟩
  have := isInOrbitNu_mul_sq (inv_ne_zero hc) h
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul] at this

end Sub

end SingleBlock

end GSpinGGP
