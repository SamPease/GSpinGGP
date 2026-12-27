/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.QuadraticForms

/-!
# Hyperbolic splitting from an orthogonal isometric embedding

The converse direction of `LeviAux.exists_isometry_orthogonal_of_equivalent_hypForm_prod`
(`Foundations/QuadraticForms.lean`): if `Q` is a nondegenerate quadratic form on `V`, `U ≤ V` is
totally isotropic, and `j : Q' →qᵢ Q` is an isometric embedding of a nondegenerate quadratic space
`Q'` on `X` whose image is orthogonal to `U` with `dim X + 2 dim U = dim V`, then
`Q ≅ H^{dim U} ⊥ Q'` (`equivalent_hypForm_prod_of_isometry_orthogonal`).

Proof: `W̃ = range j` is nondegenerate (isometric to `Q'`), so `R = W̃^⊥` is nondegenerate of
dimension `2 dim U` and contains the totally isotropic subspace `U`; hence `R ≅ H^{dim U}` by
`LeviAux.exists_hypSplit`, giving `Q ≅ W̃ ⊥ R ≅ H^{dim U} ⊥ Q'`.
-/

open Module QuadraticMap

namespace GSpinGGP

section HyperbolicSplit

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V X : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]

/-- **Hyperbolic splitting from an orthogonal isometric embedding**: if `Q` and `Q'` are
nondegenerate, `U ≤ V` is totally isotropic, and `j : Q' →qᵢ Q` has image orthogonal to `U` with
`finrank K X + 2 * finrank K U = finrank K V`, then `Q` is isometric to
`(hypForm K (finrank K U)).prod Q'`. -/
theorem equivalent_hypForm_prod_of_isometry_orthogonal
    (Q : QuadraticForm K V) (hQ : IsNondeg Q)
    (U : Submodule K V) (hU : IsTotallyIsotropic Q U)
    {Q' : QuadraticForm K X} (hQ' : IsNondeg Q')
    (j : Q' →qᵢ Q) (hj : ∀ x, ∀ z ∈ U, polar Q (j x) z = 0)
    (hdim : finrank K X + 2 * finrank K U = finrank K V) :
    Q.Equivalent ((hypForm K (finrank K U)).prod Q') := by
  have hQn : Q.Nondegenerate := (isNondeg_iff_nondegenerate Q).mp hQ
  have hBn : LinearMap.BilinForm.Nondegenerate (polarBilin Q) := nondegenerate_polar_iff.mpr hQn
  have hj_inj : Function.Injective j := injective_of_isNondeg j hQ'
  set Wt := LinearMap.range j.toLinearMap with hWt
  -- `Q' ≃qᵢ Q.restrict Wt`, so `Q.restrict Wt` is nondegenerate.
  let eWt : Q'.IsometryEquiv (Q.restrict Wt) :=
    { toLinearEquiv := LinearEquiv.ofInjective j.toLinearMap hj_inj
      map_app' := fun x => j.map_app x }
  have hWn : (Q.restrict Wt).Nondegenerate :=
    eWt.nondegenerate_iff.mp ((isNondeg_iff_nondegenerate Q').mp hQ')
  have hcomp := hWn.isCompl_orthogonal
  set R := LinearMap.BilinForm.orthogonal (polarBilin Q) Wt with hR
  have hRn : (Q.restrict R).Nondegenerate := hQn.nondegenerate_restrict_orthogonal hWn
  -- `U ≤ R` since `j(X)` is orthogonal to `U`.
  have hUR : U ≤ R := fun u hu => by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨x, rfl⟩
    exact hj x u hu
  -- `R` has dimension `2 * dim U` and contains the totally isotropic `U`, so `R ≅ H^{dim U}`.
  set U' := U.comap R.subtype
  have hU'iso : IsTotallyIsotropic (Q.restrict R) U' := fun u hu => hU _ hu
  have hU'dim : finrank K U' = finrank K U := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.mpr hUR]
  obtain ⟨k, Q'', -, ⟨e2⟩⟩ := LeviAux.exists_hypSplit (Q.restrict R)
    ((isNondeg_iff_nondegenerate _).mpr hRn) U' hU'iso
  rw [hU'dim] at e2
  have dWt : finrank K Wt = finrank K X := eWt.toLinearEquiv.finrank_eq.symm
  have dR : finrank K R = finrank K V - finrank K Wt :=
    LinearMap.BilinForm.finrank_orthogonal hBn Wt
  have de2 := e2.toLinearEquiv.finrank_eq
  simp only [finrank_prod, finrank_fin_fun] at de2
  have hk : k = 0 := by omega
  subst hk
  let e0 : ((hypForm K (finrank K U)).prod Q'').IsometryEquiv (hypForm K (finrank K U)) :=
    { toLinearEquiv :=
        { toFun := Prod.fst
          invFun := fun x => (x, 0)
          left_inv := fun p => Prod.ext rfl (Subsingleton.elim 0 p.2)
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_app' := fun p => by
        have hp2 : p.2 = 0 := Subsingleton.elim p.2 0
        change hypForm K (finrank K U) p.1 = hypForm K (finrank K U) p.1 + Q'' p.2
        rw [hp2, map_zero, add_zero] }
  have hR_hyp : (Q.restrict R).Equivalent (hypForm K (finrank K U)) := ⟨e2.trans e0⟩
  have hQ_prod : Q.Equivalent ((Q.restrict Wt).prod (Q.restrict R)) :=
    ⟨(IsometryEquiv.prodRestrictOrthogonal Q Wt hcomp).symm⟩
  exact (hQ_prod.trans (LeviAux.equiv_prod ⟨eWt.symm⟩ hR_hyp)).trans (LeviAux.equiv_comm _ _)

end HyperbolicSplit

end GSpinGGP
