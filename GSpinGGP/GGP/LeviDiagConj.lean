/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.TorusEmbed
import GSpinGGP.Foundations.OrthogonalSum
import GSpinGGP.Literature.GSpin
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Extension
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

/-!
# The diagonal of a Levi embedding

For a Levi embedding `ι : G̃(F) → M = P/U` (`GGPData.IsLeviEmbedding`), the two factors of `G̃` are
embedded into `W` and `V` by independent isometric embeddings, so `ι(diag' x)` is not literally of
the form `diag y`.  It is `G(F)`-conjugate to `diag (GSpin.map j x)` for a fixed isometric embedding
`j : W̃ → W`:

* `GSpin.map_comp`: functoriality of `GSpin.map`.
* `exists_det_one_comp_eq`: two isometric embeddings `a b : Q₁ → Q₂` of a nondegenerate space into a
  nondegenerate space of larger dimension differ by an isometry of determinant one of `Q₂` (Witt's
  extension theorem, corrected by a reflection in `(range b)^⊥`).
* `exists_specPIso_comp_eq`: hence `b = P(v) ∘ a` for some `v ∈ GSpin(Q₂)`;
  `map_specPIso_comp`, `GSpin.map_specPIso_comp`: `C(P(v) ∘ f)` is `C(f)` followed by
  conjugation by `v`.
* `exists_conj_map_eq_map`: hence `GSpin.map a` and `GSpin.map b` are conjugate by an element of
  `GSpin(Q₂)`.
* `GGPData.IsLeviEmbedding.exists_conj_diag`: `ι(diag' x) = [p]` with `p` conjugate in `G(F)` to
  `diag (GSpin.map j x)`, uniformly in `x` (a step towards Thesis Lemma 7.3.1).
-/

open Module

namespace GSpinGGP

section General

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup V₃] [Module K V₃]
  {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂} {Q₃ : QuadraticForm K V₃}

/-- Functoriality of `GSpin.map`. -/
theorem GSpin.map_comp [Module.Finite K V₁] [Module.Finite K V₂] (f : Q₂ →qᵢ Q₃)
    (g : Q₁ →qᵢ Q₂) (h₁ : IsNondeg Q₁) (h₂ : IsNondeg Q₂) (x : GSpin Q₁) :
    GSpin.map (f.comp g) h₁ x = GSpin.map f h₂ (GSpin.map g h₁ x) :=
  Subtype.ext (Units.ext (AlgHom.congr_fun (CliffordAlgebra.map_comp_map f g)
    ((x : (CliffordAlgebra Q₁)ˣ) : CliffordAlgebra Q₁)).symm)

/-- `C(P(v) ∘ f)` is `C(f)` followed by conjugation by `v`. -/
theorem map_specPIso_comp (v : GSpin Q₂) (f : Q₁ →qᵢ Q₂) (z : CliffordAlgebra Q₁) :
    CliffordAlgebra.map ((specPIso v).toIsometry.comp f) z =
      ((v : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂) * CliffordAlgebra.map f z *
        (((v : (CliffordAlgebra Q₂)ˣ)⁻¹ : (CliffordAlgebra Q₂)ˣ) : CliffordAlgebra Q₂) := by
  rw [← map_specPIso_apply]
  exact (AlgHom.congr_fun (CliffordAlgebra.map_comp_map _ _) z).symm

/-- `GSpin.map (P(v) ∘ f)` is `GSpin.map f` followed by conjugation by `v`. -/
theorem GSpin.map_specPIso_comp [Module.Finite K V₁] [Module.Finite K V₂] (v : GSpin Q₂)
    (f : Q₁ →qᵢ Q₂) (h₁ : IsNondeg Q₁) (x : GSpin Q₁) :
    GSpin.map ((specPIso v).toIsometry.comp f) h₁ x = v * GSpin.map f h₁ x * v⁻¹ :=
  Subtype.ext (Units.ext (GSpinGGP.map_specPIso_comp v f _))

variable [FiniteDimensional K V₁] [FiniteDimensional K V₂]

/-- **Witt extension with determinant one.**  Two isometric embeddings `a b : Q₁ → Q₂` of a
nondegenerate space into a nondegenerate space of larger dimension differ by an isometry of `Q₂` of
determinant one. -/
theorem exists_det_one_comp_eq (hQ₁ : IsNondeg Q₁) (hQ₂ : IsNondeg Q₂) (a b : Q₁ →qᵢ Q₂)
    (hlt : finrank K V₁ < finrank K V₂) :
    ∃ g : V₂ ≃ₗ[K] V₂, (∀ v, Q₂ (g v) = Q₂ v) ∧ LinearMap.det (g : V₂ →ₗ[K] V₂) = 1 ∧
      ∀ w, g (a w) = b w := by
  classical
  have ha := injective_of_isNondeg a hQ₁
  have hb := injective_of_isNondeg b hQ₁
  set ea := LinearEquiv.ofInjective a.toLinearMap ha
  set eb := LinearEquiv.ofInjective b.toLinearMap hb
  have hea : ∀ y : LinearMap.range a.toLinearMap, (y : V₂) = a (ea.symm y) := fun y => by
    conv_lhs => rw [← ea.apply_symm_apply y]
    rfl
  -- the isometry `range a ≃ range b`, `a w ↦ b w`
  let f : (Q₂.restrict (LinearMap.range a.toLinearMap)).IsometryEquiv
      (Q₂.restrict (LinearMap.range b.toLinearMap)) :=
    { toLinearEquiv := ea.symm.trans eb
      map_app' := fun y => by
        change Q₂ (b (ea.symm y)) = Q₂ y
        rw [hea y, a.map_app, b.map_app] }
  have hf : ∀ w, (f (ea w) : V₂) = b w := fun w => by
    change b (ea.symm (ea w)) = b w
    rw [LinearEquiv.symm_apply_apply]
  have hW : IsNondeg (Q₂.comp (LinearMap.range a.toLinearMap).subtype) := by
    refine LeviAux.isNondeg_of_isometryEquiv (Q := Q₁)
      { toLinearEquiv := ea, map_app' := fun w => ?_ } hQ₁
    exact a.map_app w
  obtain ⟨e, he⟩ := QuadraticMap.IsometryEquiv.exists_extension f
    ((isNondeg_iff_nondegenerate _).1 hW)
  have hea' : ∀ w, e (a w) = b w := fun w => by
    have := he (ea w)
    rwa [hf] at this
  rcases det_isometryEquiv_eq_one_or hQ₂ e with hdet | hdet
  · exact ⟨e.toLinearEquiv, e.map_app, hdet, hea'⟩
  -- correct the determinant by a reflection in `(range b)^⊥`
  set B := LinearMap.range b.toLinearMap
  set A := LinearMap.BilinForm.orthogonal Q₂.polarBilin B
  have hBnd : (Q₂.restrict B).Nondegenerate :=
    f.nondegenerate_iff.mp ((isNondeg_iff_nondegenerate _).1 hW)
  have hc : IsCompl B A := hBnd.isCompl_orthogonal
  have hAorth : ∀ x ∈ A, ∀ w, QuadraticMap.polar Q₂ x (b w) = 0 := fun x hx w => by
    rw [QuadraticMap.polar_comm]
    exact hx (b w) ⟨w, rfl⟩
  have hAorth' : ∀ x ∈ A, ∀ w, bform Q₂ x (b w) = 0 := fun x hx w => by
    have h := hAorth x hx w
    rw [polar_eq_two_mul_bform] at h
    exact (mul_eq_zero.1 h).resolve_left (Invertible.ne_zero 2)
  have hAnd : IsNondeg (Q₂.comp A.subtype) := by
    rw [isNondeg_iff] at hQ₂ ⊢
    intro x hx
    refine Subtype.ext (hQ₂ _ fun v => ?_)
    obtain ⟨y, z, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl hc v
    obtain ⟨w, hw⟩ := y.property
    rw [map_add, ← hw]
    rw [show bform Q₂ x (b.toLinearMap w) = 0 from hAorth' _ x.property w, zero_add,
      ← bform_comp_subtype]
    exact hx z
  have hApos : 0 < finrank K A := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hc
    have h2 : finrank K B = finrank K V₁ := (LinearEquiv.finrank_eq eb).symm
    omega
  have hAnt : Nontrivial A := Module.finrank_pos_iff.1 hApos
  obtain ⟨u, hu⟩ : ∃ u : A, Q₂ u ≠ 0 := by
    refine QuadraticMap.exists_quadraticMap_ne_zero (Q := Q₂.comp A.subtype) fun h0 => ?_
    obtain ⟨x, hx⟩ := exists_ne (0 : A)
    refine hx ((isNondeg_iff _).1 hAnd x fun y => ?_)
    change QuadraticMap.associated (Q₂.comp A.subtype) x y = 0
    rw [show QuadraticMap.associated (Q₂.comp A.subtype) = QuadraticMap.associated' _ from rfl, h0]
    rfl
  have : Invertible (Q₂ u) := invertibleOfNonzero hu
  set r := TauCeti.QuadraticMap.reflection Q₂ (u : V₂)
  have hr : ∀ y, r y = y - (⅟(Q₂ u) * QuadraticMap.polar Q₂ u y) • (u : V₂) :=
    TauCeti.QuadraticMap.reflection_apply Q₂ (u : V₂)
  have hrQ : ∀ y, Q₂ (r y) = Q₂ y :=
    TauCeti.QuadraticMap.reflection_mem_orthogonalGroup (Q := Q₂) (v := (u : V₂))
  refine ⟨e.toLinearEquiv.trans r, fun v => (hrQ _).trans (e.map_app v), ?_, fun w => ?_⟩
  · have hdr : LinearMap.det (r : V₂ →ₗ[K] V₂) = -1 := by
      rw [← LinearEquiv.coe_det, TauCeti.QuadraticMap.det_reflection, Units.val_neg,
        Units.val_one]
    change LinearMap.det ((r : V₂ →ₗ[K] V₂) ∘ₗ (e.toLinearEquiv : V₂ →ₗ[K] V₂)) = 1
    rw [LinearMap.det_comp, hdr, hdet]
    ring
  · change r (e (a w)) = b w
    rw [hea', hr, hAorth _ u.property, mul_zero, zero_smul, sub_zero]

omit [FiniteDimensional K V₁] [FiniteDimensional K V₂] in
/-- **Two isometric embeddings into a larger nondegenerate space differ by `P(v)`**,
`v ∈ GSpin(Q₂)` (`exists_det_one_comp_eq`, `gspin_specP_surjective_SO`). -/
theorem exists_specPIso_comp_eq [Module.Finite K V₁] [Module.Finite K V₂] (hQ₁ : IsNondeg Q₁)
    (hQ₂ : IsNondeg Q₂) (a b : Q₁ →qᵢ Q₂) (hlt : finrank K V₁ < finrank K V₂) :
    ∃ v : GSpin Q₂, (specPIso v).toIsometry.comp a = b := by
  obtain ⟨g, hgQ, hgdet, hab⟩ := exists_det_one_comp_eq hQ₁ hQ₂ a b hlt
  obtain ⟨v, hv⟩ := gspin_specP_surjective_SO Q₂ hQ₂ g hgQ hgdet
  refine ⟨v, ?_⟩
  ext w
  change specP Q₂ v (a w) = b w
  rw [hv, hab]

/-- Under the hypotheses of `exists_det_one_comp_eq`, `GSpin.map a` and `GSpin.map b` are conjugate
by an element of `GSpin(Q₂)`. -/
theorem exists_conj_map_eq_map (hQ₁ : IsNondeg Q₁) (hQ₂ : IsNondeg Q₂) (a b : Q₁ →qᵢ Q₂)
    (hlt : finrank K V₁ < finrank K V₂) :
    ∃ v : GSpin Q₂, ∀ x : GSpin Q₁, v * GSpin.map a hQ₁ x * v⁻¹ = GSpin.map b hQ₁ x := by
  obtain ⟨v, hv⟩ := exists_specPIso_comp_eq hQ₁ hQ₂ a b hlt
  exact ⟨v, fun x => by rw [← GSpin.map_specPIso_comp v a hQ₁ x, hv]⟩

end General

section Levi

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- **`ι(diag' x)` is conjugate to a diagonal element** (a step towards Thesis Lemma 7.3.1).  For a
Levi embedding `ι`, there are an isometric embedding `j : W̃ → W` and `v ∈ GSpin(V)` such that for
every `x ∈ GSpin(W̃)`, `ι(diag' x)` is the class of some `p ∈ P` with `(1, v) p (1, v)⁻¹ =
diag (GSpin.map j x)`.  Directly `j = jW`; when the two factors are swapped, `j = jW ∘ (W̃ ⊆ Ṽ)`.
In both cases the `V`-components are two isometric embeddings of `W̃` into `V`, and
`dim W̃ < dim V`, so they differ by an element of `SO(V)` (`exists_conj_map_eq_map`). -/
theorem IsLeviEmbedding.exists_conj_diag {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot FW FV} (h : d.IsLeviEmbedding FW FV d' ι) :
    ∃ (j : d'.QW →qᵢ d.QW) (v : ↥(GSpin d.QV)), ∀ x : ↥(GSpin d'.QW),
      ∃ p : ↥(d.whittB FW FV), ι (d'.diag x) = QuotientGroup.mk p ∧
        d.inr v * (p : ↥d.G) * (d.inr v)⁻¹ = d.diag (GSpin.map j d'.nondeg x) := by
  -- conjugating the second factor: `(1, v) (y, z) (1, v)⁻¹ = (y, v z v⁻¹)`
  have hconj : ∀ (v : ↥(GSpin d.QV)) (y : ↥(GSpin d.QW)) (z : ↥(GSpin d.QV)),
      d.inr v * d.pair (y, z) * (d.inr v)⁻¹ = d.pair (y, v * z * v⁻¹) := fun v y z => by
    simp only [inr, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.inr_apply, ← map_mul,
      ← map_inv, Prod.mk_mul_mk, Prod.inv_mk, one_mul, inv_one, mul_one]
  have hdiag : ∀ y : ↥(GSpin d.QW), d.diag y = d.pair (y, d.incl y) := fun _ => rfl
  rcases h with ⟨jW, jV, -, -, hW, hV, hι⟩ | ⟨jW, jV, -, -, hW, hV, hι⟩
  · have hlt : finrank F (Fin d'.m → F) < finrank F d.V := by
      simp only [Module.finrank_prod, Module.finrank_fin_fun]
      omega
    obtain ⟨v, hv⟩ := exists_conj_map_eq_map d'.nondeg d.nondeg_QV
      (jV.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ))
      ((QuadraticMap.Isometry.inl d.QW d.QZ).comp jW) hlt
    refine ⟨jW, v, fun x => ?_⟩
    obtain ⟨p, hp, hιp⟩ := hι (d'.diag x)
    refine ⟨p, hιp, ?_⟩
    rw [hp, hconj, hdiag]
    change d.pair (GSpin.map jW d'.nondeg x,
      v * GSpin.map jV d'.nondeg_QV
        (GSpin.map (QuadraticMap.Isometry.inl d'.QW d'.QZ) d'.nondeg x) * v⁻¹) =
      d.pair (GSpin.map jW d'.nondeg x,
          GSpin.map (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg (GSpin.map jW d'.nondeg x))
    rw [← GSpin.map_comp, ← GSpin.map_comp, hv]
  · have hlt : finrank F (Fin d'.m → F) < finrank F d.V := by
      simp only [Module.finrank_prod, Module.finrank_fin_fun]
      omega
    obtain ⟨v, hv⟩ := exists_conj_map_eq_map d'.nondeg d.nondeg_QV jV
      ((QuadraticMap.Isometry.inl d.QW d.QZ).comp
        (jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ))) hlt
    refine ⟨jW.comp (QuadraticMap.Isometry.inl d'.QW d'.QZ), v, fun x => ?_⟩
    obtain ⟨p, hp, hιp⟩ := hι (d'.diag x)
    refine ⟨p, hιp, ?_⟩
    rw [hp, hconj, hdiag]
    change d.pair (GSpin.map jW d'.nondeg_QV
        (GSpin.map (QuadraticMap.Isometry.inl d'.QW d'.QZ) d'.nondeg x),
      v * GSpin.map jV d'.nondeg x * v⁻¹) = d.pair (_, GSpin.map
        (QuadraticMap.Isometry.inl d.QW d.QZ) d.nondeg (GSpin.map _ d'.nondeg x))
    rw [← GSpin.map_comp, ← GSpin.map_comp, hv]

end GGPData

end Levi

end GSpinGGP
