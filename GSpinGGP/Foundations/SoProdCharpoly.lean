/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpin
import GSpinGGP.Foundations.BilinFormAdjoint
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Charpoly.Pi

/-!
# `ad (Y ⊕ 0)` on `so(V₁ ⊕ V₂)`

For an orthogonal sum `V = V₁ ⊕ V₂` of quadratic spaces with `V₂` nondegenerate and `Y ∈ so(V₁)`,
the Lie algebra `so(V)` is an extension
`0 → so(V₁) × so(V₂) → so(V) → Hom(V₂, V₁) → 0`
(block-diagonal part, and the upper right block `M ↦ pr₁ ∘ M ∘ ι₂`; the lower left block of a
skew `M` is minus the adjoint of the upper right one).  `ad (Y ⊕ 0)` acts on the three terms as
`ad Y × 0`, itself, and `B ↦ Y ∘ B`, so (`charpoly_ad_prodMap_zero`)
`charpoly (ad (Y ⊕ 0) on so(V))
  = charpoly (ad Y on so(V₁)) · X ^ dim so(V₂) · (charpoly Y) ^ dim V₂`
(Tau Ceti's `LinearMap.charpoly_eq_mul_of_exact` and `LinearMap.charpoly_piMap`).
`Polynomial.trailingCoeff_pow` is the power case of Mathlib's `Polynomial.trailingCoeff_mul`.
-/

open Module Polynomial

/-- The trailing coefficient of `p ^ n` is that of `p` to the `n` (no zero divisors). -/
theorem Polynomial.trailingCoeff_pow {R : Type*} [Semiring R] [NoZeroDivisors R] (p : R[X])
    (n : ℕ) : (p ^ n).trailingCoeff = p.trailingCoeff ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← pow_zero (X : R[X]), trailingCoeff_X_pow]
  | succ n ih => rw [pow_succ, trailingCoeff_mul, ih, pow_succ]

namespace GSpinGGP

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]

theorem mem_skewAdjointLieSubalgebra_bform_iff {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (M : Module.End K V) :
    M ∈ skewAdjointLieSubalgebra (bform Q) ↔ ∀ u v, bform Q (M u) v = -bform Q u (M v) := by
  change M ∈ (bform Q).skewAdjointSubmodule ↔ _
  rw [LinearMap.mem_skewAdjointSubmodule, LinearMap.isSkewAdjoint_iff]

namespace SoProd

variable (Q₁ : QuadraticForm K V₁) (Q₂ : QuadraticForm K V₂)

/-- The block-diagonal inclusion `so(V₁) × so(V₂) → so(V₁ ⊕ V₂)`, `(A, D) ↦ A ⊕ D`. -/
def incl : (↥(skewAdjointLieSubalgebra (bform Q₁)) × ↥(skewAdjointLieSubalgebra (bform Q₂))) →ₗ[K]
    ↥(skewAdjointLieSubalgebra (bform (Q₁.prod Q₂))) where
  toFun p := ⟨(p.1 : Module.End K V₁).prodMap (p.2 : Module.End K V₂), by
    rw [mem_skewAdjointLieSubalgebra_bform_iff]
    intro u v
    have h1 := (mem_skewAdjointLieSubalgebra_bform_iff _).mp p.1.2 u.1 v.1
    have h2 := (mem_skewAdjointLieSubalgebra_bform_iff _).mp p.2.2 u.2 v.2
    simp only [bform_prod, LinearMap.prodMap_apply, h1, h2]
    ring⟩
  map_add' p q := Subtype.ext (LinearMap.ext fun _ => by simp)
  map_smul' c p := Subtype.ext (LinearMap.ext fun _ => by simp)

/-- The upper right block `so(V₁ ⊕ V₂) → Hom(V₂, V₁)`, `M ↦ pr₁ ∘ M ∘ ι₂`. -/
def corner : ↥(skewAdjointLieSubalgebra (bform (Q₁.prod Q₂))) →ₗ[K] (V₂ →ₗ[K] V₁) where
  toFun M := (LinearMap.fst K V₁ V₂).comp ((M : Module.End K (V₁ × V₂)).comp
    (LinearMap.inr K V₁ V₂))
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

theorem corner_apply (M : ↥(skewAdjointLieSubalgebra (bform (Q₁.prod Q₂)))) (z : V₂) :
    corner Q₁ Q₂ M z = ((M : Module.End K (V₁ × V₂)) (0, z)).1 := rfl

theorem incl_injective : Function.Injective (incl Q₁ Q₂) := by
  intro p q h
  have h' := congrArg (fun M : ↥(skewAdjointLieSubalgebra (bform (Q₁.prod Q₂))) =>
    (M : Module.End K (V₁ × V₂))) h
  refine Prod.ext (Subtype.ext (LinearMap.ext fun v => ?_))
    (Subtype.ext (LinearMap.ext fun z => ?_))
  · exact congrArg Prod.fst (LinearMap.congr_fun h' (v, 0))
  · exact congrArg Prod.snd (LinearMap.congr_fun h' (0, z))

variable {Q₁ Q₂}

/-- The adjoint `B† : V₁ → V₂` of `B : V₂ → V₁`: `b₂(B† w, z) = b₁(w, B z)`. -/
noncomputable def adj [FiniteDimensional K V₂] (Q₁ : QuadraticForm K V₁) (hQ₂ : IsNondeg Q₂)
    (B : V₂ →ₗ[K] V₁) : V₁ →ₗ[K] V₂ :=
  ((bform Q₂).toDual (show (bform Q₂).Nondegenerate from hQ₂)).symm.toLinearMap ∘ₗ B.dualMap ∘ₗ
    (bform Q₁)

theorem bform_adj [FiniteDimensional K V₂] (hQ₂ : IsNondeg Q₂) (B : V₂ →ₗ[K] V₁) (w : V₁)
    (z : V₂) : bform Q₂ (adj Q₁ hQ₂ B w) z = bform Q₁ w (B z) := by
  simp only [adj, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [LinearMap.BilinForm.apply_toDual_symm_apply, LinearMap.dualMap_apply]

theorem corner_surjective [FiniteDimensional K V₂] (hQ₂ : IsNondeg Q₂) :
    Function.Surjective (corner Q₁ Q₂) := by
  intro B
  let M : Module.End K (V₁ × V₂) :=
    (LinearMap.inl K V₁ V₂) ∘ₗ B ∘ₗ (LinearMap.snd K V₁ V₂) -
      (LinearMap.inr K V₁ V₂) ∘ₗ (adj Q₁ hQ₂ B) ∘ₗ (LinearMap.fst K V₁ V₂)
  have hM : M ∈ skewAdjointLieSubalgebra (bform (Q₁.prod Q₂)) := by
    rw [mem_skewAdjointLieSubalgebra_bform_iff]
    rintro ⟨w, z⟩ ⟨w', z'⟩
    simp only [M, bform_prod, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.snd_apply, LinearMap.fst_apply, LinearMap.inl_apply, LinearMap.inr_apply,
      Prod.fst_sub, Prod.snd_sub, sub_zero, zero_sub, map_neg, LinearMap.neg_apply]
    rw [bform_adj hQ₂, bform_comm Q₂ z (adj Q₁ hQ₂ B w'), bform_adj hQ₂, bform_comm Q₁ (B z) w']
    simp
  refine ⟨⟨M, hM⟩, LinearMap.ext fun z => ?_⟩
  simp [corner_apply, M]

theorem exact_incl_corner (hQ₂ : IsNondeg Q₂) :
    Function.Exact (incl Q₁ Q₂) (corner Q₁ Q₂) := by
  intro M
  constructor
  · intro hM
    have hc : ∀ z, ((M : Module.End K (V₁ × V₂)) (0, z)).1 = 0 := fun z =>
      LinearMap.congr_fun hM z
    have hsk := (mem_skewAdjointLieSubalgebra_bform_iff _).mp M.2
    have hs : ∀ w, ((M : Module.End K (V₁ × V₂)) (w, 0)).2 = 0 := by
      intro w
      refine hQ₂.1 _ fun z => ?_
      have h := hsk (w, 0) (0, z)
      rw [bform_prod, bform_prod, hc z] at h
      simpa using h
    let A : Module.End K V₁ := (LinearMap.fst K V₁ V₂) ∘ₗ (M : Module.End K (V₁ × V₂)) ∘ₗ
      (LinearMap.inl K V₁ V₂)
    let D : Module.End K V₂ := (LinearMap.snd K V₁ V₂) ∘ₗ (M : Module.End K (V₁ × V₂)) ∘ₗ
      (LinearMap.inr K V₁ V₂)
    have hdec : ∀ w z, (M : Module.End K (V₁ × V₂)) (w, z) = (A w, D z) := by
      intro w z
      have e : ((w, z) : V₁ × V₂) = (w, 0) + (0, z) := by simp
      rw [e, map_add]
      refine Prod.ext ?_ ?_
      · simp [A, hc z]
      · simp [D, hs w]
    have hA : A ∈ skewAdjointLieSubalgebra (bform Q₁) := by
      rw [mem_skewAdjointLieSubalgebra_bform_iff]
      intro u v
      have h := hsk (u, 0) (v, 0)
      rw [hdec, hdec, bform_prod, bform_prod] at h
      simpa using h
    have hD : D ∈ skewAdjointLieSubalgebra (bform Q₂) := by
      rw [mem_skewAdjointLieSubalgebra_bform_iff]
      intro u v
      have h := hsk (0, u) (0, v)
      rw [hdec, hdec, bform_prod, bform_prod] at h
      simpa using h
    refine ⟨(⟨A, hA⟩, ⟨D, hD⟩), Subtype.ext (LinearMap.ext fun ⟨w, z⟩ => ?_)⟩
    exact (hdec w z).symm
  · rintro ⟨p, rfl⟩
    exact LinearMap.ext fun z => by simp [corner_apply, incl]

end SoProd

open SoProd in
/-- **`ad (Y ⊕ 0)` on `so(V₁ ⊕ V₂)`**, for `Y ∈ so(V₁)` and `V₂` nondegenerate:
`charpoly = charpoly (ad Y on so(V₁)) · X ^ dim so(V₂) · (charpoly Y) ^ dim V₂`.  The maps are
given pointwise (`hf`, `hf₁`), so that any restriction of the commutator may be used. -/
theorem charpoly_ad_prodMap_zero [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂} (hQ₂ : IsNondeg Q₂)
    {Y : Module.End K V₁}
    (f : Module.End K ↥(skewAdjointLieSubalgebra (bform (Q₁.prod Q₂))))
    (hf : ∀ M, (f M : Module.End K (V₁ × V₂)) =
      Y.prodMap 0 * (M : Module.End K (V₁ × V₂)) - (M : Module.End K (V₁ × V₂)) * Y.prodMap 0)
    (f₁ : Module.End K ↥(skewAdjointLieSubalgebra (bform Q₁)))
    (hf₁ : ∀ A, (f₁ A : Module.End K V₁) = Y * (A : Module.End K V₁) - (A : Module.End K V₁) * Y) :
    f.charpoly = f₁.charpoly * X ^ finrank K ↥(skewAdjointLieSubalgebra (bform Q₂)) *
      Y.charpoly ^ finrank K V₂ := by
  classical
  let fQ : Module.End K (V₂ →ₗ[K] V₁) := LinearMap.llcomp K V₂ V₁ V₁ Y
  have hN : f ∘ₗ incl Q₁ Q₂ = incl Q₁ Q₂ ∘ₗ (f₁.prodMap 0) := by
    refine LinearMap.ext fun p => Subtype.ext (LinearMap.ext fun ⟨w, z⟩ => ?_)
    change (f (incl Q₁ Q₂ p) : Module.End K (V₁ × V₂)) (w, z) = _
    rw [hf]
    simp [incl, hf₁]
  have hQ : corner Q₁ Q₂ ∘ₗ f = fQ ∘ₗ corner Q₁ Q₂ := by
    refine LinearMap.ext fun M => LinearMap.ext fun z => ?_
    change ((f M : Module.End K (V₁ × V₂)) (0, z)).1 = Y (((M : Module.End K (V₁ × V₂)) (0, z)).1)
    rw [hf]
    simp [Prod.mk_zero_zero]
  rw [LinearMap.charpoly_eq_mul_of_exact (incl_injective Q₁ Q₂) (corner_surjective hQ₂)
    (exact_incl_corner hQ₂) hN hQ, LinearMap.charpoly_prodMap, LinearMap.charpoly_zero]
  congr 1
  -- `Hom(V₂, V₁) ≃ (Fin n → V₁)` through a basis of `V₂`
  let b := Module.finBasis K V₂
  let e : (Fin (finrank K V₂) → V₁) ≃ₗ[K] (V₂ →ₗ[K] V₁) := b.constr K
  have hconj : e.symm.conj fQ = LinearMap.piMap (fun _ : Fin (finrank K V₂) => Y) := by
    refine LinearMap.ext fun v => e.injective ?_
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    change Y ∘ₗ b.constr K v = b.constr K (fun i => Y (v i))
    exact (b.constr_comp K Y v).symm
  rw [← LinearEquiv.charpoly_conj e.symm fQ, hconj, LinearMap.charpoly_piMap,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end GSpinGGP
