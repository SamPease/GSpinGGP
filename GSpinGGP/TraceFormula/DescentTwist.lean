/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentDomainTorus
import GSpinGGP.GGP.LeviEmbeddingTopology
import GSpinGGP.GGP.PairBlock
import GSpinGGP.Foundations.OrthogonalExp

/-!
# Twisting `GSpin(W'_x)` by the normalizer of `x`

For `g ∈ GSpin(W)` whose action `P(g)` preserves a nondegenerate subspace `j(W̃)`, conjugation by
`g` maps `GSpin(W̃) ⊆ GSpin(W)` to itself.

* `GSpin.exists_conj_map_eq`: `g · μ(y) · g⁻¹ = μ(y₂)` for some `y₂`.
* `GSpin.conj_map_eq_of_specP_eq`: if `P(g) = P(μ g')` on `j(W̃)`, conjugation by `g` on the
  image of `μ` is conjugation by `μ(g')`.
* `GSpin.exists_conj_map_monoidHom`: the twist `y ↦ y₂` is a continuous homomorphism.
-/

noncomputable section

open Module Topology CliffordAlgebra

namespace GSpinGGP

section GeneralField

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
  {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}

/-- **Conjugation by `g` preserves `μ(GSpin(W̃))` when `P(g)` preserves `j(W̃)`.**  `g μ(y) g⁻¹`
acts trivially on `j(W̃)^⊥`: for `u ⊥ j(W̃)`, `P(g)⁻¹ u ⊥ P(g)⁻¹ j(W̃) = j(W̃)` (`P(g)` is an
isometry mapping `j(W̃)` into, hence onto, itself), so `P(μ y)` fixes `P(g)⁻¹ u`; then
`mem_range_map_of_fixes_orth`. -/
theorem GSpin.exists_conj_map_eq (hQ₂ : IsNondeg Q₂) (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁)
    {g : GSpin Q₂} (hg : ∀ w, ∃ w', specP Q₂ g (j w) = j w') (y : GSpin Q₁) :
    ∃ y₂ : GSpin Q₁, g * GSpin.map j hj y * g⁻¹ = GSpin.map j hj y₂ := by
  have hmem := mem_range_map_of_fixes_orth hQ₂ j hj (g := g * GSpin.map j hj y * g⁻¹)
    (fun u hu => by
      have horth : ∀ w, QuadraticMap.polar Q₂ (j w) (specP Q₂ g⁻¹ u) = 0 := fun w => by
        obtain ⟨w', hw'⟩ := hg w
        rw [← Steinberg.polar_specP g, hw', ← specP_mul_apply, mul_inv_cancel, map_one]
        exact hu w'
      rw [specP_mul_apply, specP_mul_apply, specP_map_apply_of_orth j hj y horth,
        ← specP_mul_apply, mul_inv_cancel, map_one]
      rfl)
  obtain ⟨y₂, hy₂⟩ := hmem
  exact ⟨y₂, hy₂.symm⟩

omit [FiniteDimensional K V₂] in
/-- **Conjugation by `g` on `μ(GSpin(W̃))` is conjugation by `μ(g')` when `P(g) = P(μ g')` on
`j(W̃)`**: `μ(g')⁻¹ g` fixes `j(W̃)` pointwise, so commutes with `μ(GSpin(W̃))`
(`GSpin.commute_map_of_specP_eq`). -/
theorem GSpin.conj_map_eq_of_specP_eq (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) {g : GSpin Q₂}
    {g' : GSpin Q₁} (hg : ∀ w, specP Q₂ g (j w) = j (specP Q₁ g' w)) (y : GSpin Q₁) :
    g * GSpin.map j hj y * g⁻¹ = GSpin.map j hj (g' * y * g'⁻¹) := by
  have hk : ∀ w, specP Q₂ ((GSpin.map j hj g')⁻¹ * g) (j w) = j w := fun w => by
    rw [specP_mul_apply, hg, ← specP_map_apply j hj, ← specP_mul_apply, inv_mul_cancel, map_one]
    rfl
  have hc := (GSpin.commute_map_of_specP_eq j hj hk y).eq
  have hg' : g = GSpin.map j hj g' * ((GSpin.map j hj g')⁻¹ * g) := by group
  rw [hg', mul_assoc (GSpin.map j hj g'), hc, map_mul, map_mul, map_inv]
  group

end GeneralField

section Topology

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
  [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
  {Q₁ : QuadraticForm F V₁} {Q₂ : QuadraticForm F V₂}

/-- **The twist by `g` is a continuous homomorphism** `τ : GSpin(W̃) → GSpin(W̃)` with
`μ(τ y) = g μ(y) g⁻¹` (`GSpin.exists_conj_map_eq`; `μ` is injective, and a closed embedding,
`GSpin.isClosedEmbedding_map`). -/
theorem GSpin.exists_conj_map_monoidHom (hQ₂ : IsNondeg Q₂) (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁)
    {g : GSpin Q₂} (hg : ∀ w, ∃ w', specP Q₂ g (j w) = j w') :
    ∃ τ : GSpin Q₁ →* GSpin Q₁, Continuous τ ∧
      ∀ y, GSpin.map j hj (τ y) = g * GSpin.map j hj y * g⁻¹ := by
  choose f hf using GSpin.exists_conj_map_eq hQ₂ j hj hg
  have hinj := GSpin.map_injective j hj
  let τ : GSpin Q₁ →* GSpin Q₁ :=
    { toFun := f
      map_one' := hinj (by rw [← hf, map_one]; group)
      map_mul' := fun a b => hinj (by
        rw [map_mul, ← hf, ← hf, ← hf, map_mul]
        group) }
  refine ⟨τ, ?_, fun y => (hf y).symm⟩
  refine (GSpin.isClosedEmbedding_map j hj).isEmbedding.continuous_iff.mpr ?_
  have : (GSpin.map j hj) ∘ τ = fun y => g * GSpin.map j hj y * g⁻¹ :=
    funext fun y => (hf y).symm
  rw [this]
  exact ((continuous_const.mul (GSpin.continuous_map j hj)).mul continuous_const)

end Topology

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **Twisting `G'_x` by an element `g` with `P(g)` commuting with `P(x)`**: a continuous
homomorphism `α : G'_x → G'_x` with `ι(α z) = diag(g) ι(z) diag(g)⁻¹`, `ι = fixEmbed`.  `P(g)`
preserves `W'_x` (`mapsTo_fixedSub_of_commute`) and `P(incl g) = P(g) ⊕ 1` preserves
`V'_x = W'_x ⊕ Z`; twist each factor (`GSpin.exists_conj_map_monoidHom`). -/
theorem exists_twist_fixEmbed {g : ↥(GSpin d.QW)}
    (hg : Commute (specP d.QW g) (specP d.QW x)) :
    ∃ α : (d.restrictFix x hx).G →* (d.restrictFix x hx).G, Continuous α ∧
      ∀ z, d.fixEmbed hx (α z) = d.diag g * d.fixEmbed hx z * (d.diag g)⁻¹ := by
  have hW : ∀ w, ∃ w', specP d.QW g (d.fixIsoW x w) = d.fixIsoW x w' := fun w =>
    let ⟨w', hw'⟩ := d.fixIsoW_surj x (mapsTo_fixedSub_of_commute hg _ (d.fixIsoW_mem x w))
    ⟨w', hw'.symm⟩
  have hV : ∀ v, ∃ v', specP d.QV (d.incl g) (d.fixIsoV hx v) = d.fixIsoV hx v' := fun v => by
    obtain ⟨w', hw'⟩ := hW v.1
    refine ⟨(w', v.2), ?_⟩
    rw [fixIsoV_apply, fixIsoV_apply, specP_incl_apply, hw']
  obtain ⟨τW, hτWc, hτW⟩ :=
    GSpin.exists_conj_map_monoidHom d.nondeg (d.fixIsoW x) (d.restrictFix x hx).nondeg hW
  obtain ⟨τV, hτVc, hτV⟩ :=
    GSpin.exists_conj_map_monoidHom d.nondeg_QV (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV hV
  refine ⟨(d.restrictFix x hx).pair.comp ((τW.comp (d.restrictFix x hx).fst).prod
    (τV.comp (d.restrictFix x hx).snd)), ?_, fun z => ?_⟩
  · exact (d.restrictFix x hx).continuous_pair.comp
      ((hτWc.comp (d.restrictFix x hx).continuous_fst).prodMk
        (hτVc.comp (d.restrictFix x hx).continuous_snd))
  · apply d.G_ext
    · rw [fst_fixEmbed, map_mul, map_mul, map_inv, fst_fixEmbed]
      exact hτW _
    · rw [snd_fixEmbed, map_mul, map_mul, map_inv, snd_fixEmbed]
      exact hτV _

/-- `ι(diag' y) = diag(μ y)` for `ι = fixEmbed` (`incl_map_fixIsoW`). -/
theorem fixEmbed_diag_eq (y : ↥(GSpin (d.restrictFix x hx).QW)) :
    d.fixEmbed hx ((d.restrictFix x hx).diag y) =
      d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y) := by
  apply d.G_ext
  · rfl
  · exact (d.incl_map_fixIsoW hx y).symm

/-- `fixEmbed` is injective. -/
theorem fixEmbed_injective : Function.Injective (d.fixEmbed hx) := fun a b hab => by
  apply (d.restrictFix x hx).G_ext
  · exact GSpin.map_injective _ _ (by rw [← fst_fixEmbed, ← fst_fixEmbed, hab])
  · exact GSpin.map_injective _ _ (by rw [← snd_fixEmbed, ← snd_fixEmbed, hab])

/-- **The inner case of `exists_twist_fixEmbed`**: if `P(g) = P(μ g')` on `W'_x`, the twist by
`g` is conjugation by `diag'(g')` (`GSpin.conj_map_eq_of_specP_eq` on both factors;
`P(incl g) = P(g) ⊕ 1`). -/
theorem fixEmbed_conj_diag_of_specP_eq {g : ↥(GSpin d.QW)}
    {g' : ↥(GSpin (d.restrictFix x hx).QW)}
    (hg : ∀ w, specP d.QW g (d.fixIsoW x w) = d.fixIsoW x (specP (d.restrictFix x hx).QW g' w))
    (z : (d.restrictFix x hx).G) :
    d.fixEmbed hx ((d.restrictFix x hx).diag g' * z * ((d.restrictFix x hx).diag g')⁻¹) =
      d.diag g * d.fixEmbed hx z * (d.diag g)⁻¹ := by
  apply d.G_ext
  · simp only [fst_fixEmbed, map_mul, map_inv]
    change GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg g' *
        GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg ((d.restrictFix x hx).fst z) *
        (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg g')⁻¹ =
      g * GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg ((d.restrictFix x hx).fst z) * g⁻¹
    rw [← map_inv, ← map_mul, ← map_mul]
    exact (GSpin.conj_map_eq_of_specP_eq _ _ hg _).symm
  · simp only [snd_fixEmbed, map_mul, map_inv]
    change GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV ((d.restrictFix x hx).incl g') *
        GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV ((d.restrictFix x hx).snd z) *
        (GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV
          ((d.restrictFix x hx).incl g'))⁻¹ =
      d.incl g * GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV
        ((d.restrictFix x hx).snd z) * (d.incl g)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul]
    refine (GSpin.conj_map_eq_of_specP_eq _ _ (fun v => ?_) _).symm
    rw [fixIsoV_apply, fixIsoV_apply, specP_incl_apply, specP_incl_apply, hg]

include hx in
/-- **`det(P(g)|_{W'_x}) = ±1`**: `P(g)|_{W'_x}` is an isometry of the nondegenerate `W'_x`. -/
theorem det_restrict_sq_eq_one {g : ↥(GSpin d.QW)}
    (hm : ∀ v ∈ fixedSub x, (specP d.QW g : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) v ∈ fixedSub x) :
    LinearMap.det ((specP d.QW g : (Fin d.m → F) →ₗ[F] (Fin d.m → F)).restrict hm) ^ 2 = 1 := by
  refine det_sq_eq_one_of_isOrthogonal
    (B := QuadraticMap.associated (d.QW.comp (fixedSub x).subtype)) hx fun a b => ?_
  simp only [QuadraticMap.associated_apply, QuadraticMap.comp_apply, Submodule.subtype_apply,
    LinearMap.coe_restrict_apply, ← map_add, LinearEquiv.coe_coe, specP_isometry]

/-- **`P(g) = P(μ g')` on `W'_x` when `det(P(g)|_{W'_x}) = 1`**: transport `P(g)|_{W'_x}` to
`F^{dim W'_x}`; it is an isometry of determinant `1` there, hence `P(g')` for some
`g' ∈ GSpin(W'_x)` (`gspin_specP_surjective_SO`). -/
theorem exists_specP_eq_of_det_restrict {g : ↥(GSpin d.QW)}
    (hm : ∀ v ∈ fixedSub x, (specP d.QW g : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) v ∈ fixedSub x)
    (hdet : LinearMap.det ((specP d.QW g : (Fin d.m → F) →ₗ[F] (Fin d.m → F)).restrict hm) = 1) :
    ∃ g' : ↥(GSpin (d.restrictFix x hx).QW), ∀ w,
      specP d.QW g (d.fixIsoW x w) = d.fixIsoW x (specP (d.restrictFix x hx).QW g' w) := by
  set E := d.fixEquiv x
  set R := (specP d.QW g : (Fin d.m → F) →ₗ[F] (Fin d.m → F)).restrict hm with hR
  have hRinj : Function.Injective R := fun a b hab => Subtype.ext
    ((specP d.QW g).injective (congrArg Subtype.val hab))
  set σ : (Fin (d.fixDim x) → F) ≃ₗ[F] (Fin (d.fixDim x) → F) :=
    E.trans ((LinearEquiv.ofInjectiveEndo R hRinj).trans E.symm) with hσ
  have hEσ : ∀ w, E (σ w) = R (E w) := fun w => by simp [hσ]
  have hσlin : (σ : (Fin (d.fixDim x) → F) →ₗ[F] (Fin (d.fixDim x) → F)) =
      (E.symm : ↥(fixedSub x) →ₗ[F] (Fin (d.fixDim x) → F)) ∘ₗ R ∘ₗ
        (E.symm.symm : (Fin (d.fixDim x) → F) →ₗ[F] ↥(fixedSub x)) :=
    LinearMap.ext fun w => by simp [hσ]
  have hdetσ : LinearMap.det (σ : (Fin (d.fixDim x) → F) →ₗ[F] (Fin (d.fixDim x) → F)) = 1 := by
    rw [hσlin, LinearMap.det_conj, hdet]
  have hiso : ∀ w, (d.restrictFix x hx).QW (σ w) = (d.restrictFix x hx).QW w := fun w => by
    change d.QW ((E (σ w) : ↥(fixedSub x)) : Fin d.m → F) = d.QW ((E w : ↥(fixedSub x)) : _)
    rw [hEσ]
    exact specP_isometry g _
  obtain ⟨g', hg'⟩ :=
    gspin_specP_surjective_SO (d.restrictFix x hx).QW (d.restrictFix x hx).nondeg σ hiso hdetσ
  refine ⟨g', fun w => ?_⟩
  rw [hg', fixIsoW_apply, fixIsoW_apply, hEσ]
  rfl

/-- `det(P(ab)|_{W'_x}) = det(P(a)|_{W'_x}) det(P(b)|_{W'_x})`. -/
theorem det_restrict_mul {a b : ↥(GSpin d.QW)}
    (ha : ∀ v ∈ fixedSub x, (specP d.QW a : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) v ∈ fixedSub x)
    (hb : ∀ v ∈ fixedSub x, (specP d.QW b : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) v ∈ fixedSub x)
    (hab : ∀ v ∈ fixedSub x,
      (specP d.QW (a * b) : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) v ∈ fixedSub x) :
    LinearMap.det ((specP d.QW (a * b) : (Fin d.m → F) →ₗ[F] (Fin d.m → F)).restrict hab) =
      LinearMap.det ((specP d.QW a : (Fin d.m → F) →ₗ[F] (Fin d.m → F)).restrict ha) *
        LinearMap.det ((specP d.QW b : (Fin d.m → F) →ₗ[F] (Fin d.m → F)).restrict hb) := by
  rw [← map_mul]
  congr 1
  refine LinearMap.ext fun v => Subtype.ext ?_
  simp only [LinearMap.coe_restrict_apply, mul_apply_eq_comp, LinearEquiv.coe_coe]
  exact specP_mul_apply a b v

include hx in
/-- **Inner twists**: if `det(P(h)|_{W'_x}) = 1`, there is `c ∈ G'_x` with
`ι(c w c⁻¹) = diag(h) ι(w) diag(h)⁻¹` for all `w` (`exists_specP_eq_of_det_restrict`,
`fixEmbed_conj_diag_of_specP_eq`). -/
theorem exists_conj_of_det_restrict_eq_one {h : ↥(GSpin d.QW)}
    (hm : ∀ v ∈ fixedSub x, (specP d.QW h : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) v ∈ fixedSub x)
    (hdet : LinearMap.det ((specP d.QW h : (Fin d.m → F) →ₗ[F] (Fin d.m → F)).restrict hm) = 1) :
    ∃ c : (d.restrictFix x hx).G, ∀ w : (d.restrictFix x hx).G,
      d.fixEmbed hx (c * w * c⁻¹) = d.diag h * d.fixEmbed hx w * (d.diag h)⁻¹ := by
  obtain ⟨g', hg'⟩ := d.exists_specP_eq_of_det_restrict hx hm hdet
  exact ⟨(d.restrictFix x hx).diag g', d.fixEmbed_conj_diag_of_specP_eq hx hg'⟩

/-- **Twists preserve `A_{G'_x}`**: on a scalar factor, `ι(α a)` has the scalar component
`g c g⁻¹ = c`; a hyperbolic-plane factor of `A_{G'_x}` is all of `GSpin`. -/
theorem twist_mem_AG {g : ↥(GSpin d.QW)} {α : (d.restrictFix x hx).G → (d.restrictFix x hx).G}
    (hα : ∀ z, d.fixEmbed hx (α z) = d.diag g * d.fixEmbed hx z * (d.diag g)⁻¹)
    {a : (d.restrictFix x hx).G} (ha : a ∈ (d.restrictFix x hx).AG) :
    α a ∈ (d.restrictFix x hx).AG := by
  classical
  obtain ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, rfl⟩ := Subgroup.mem_map.1 ha
  refine Subgroup.mem_map.2 ⟨((d.restrictFix x hx).fst (α ((d.restrictFix x hx).pair (p₁, p₂))),
    (d.restrictFix x hx).snd (α ((d.restrictFix x hx).pair (p₁, p₂)))), ⟨?_, ?_⟩,
    (d.restrictFix x hx).G_ext rfl rfl⟩
  · change _ ∈ splitCentralGSpin _
    change p₁ ∈ splitCentralGSpin _ at hp₁
    unfold splitCentralGSpin at hp₁ ⊢
    split_ifs at hp₁ ⊢
    · trivial
    · obtain ⟨c, rfl⟩ := hp₁
      refine ⟨c, GSpin.map_injective (d.fixIsoW x) (d.restrictFix x hx).nondeg ?_⟩
      have := congrArg d.fst (hα ((d.restrictFix x hx).pair (scalarGSpin _ c, p₂)))
      rw [fst_fixEmbed] at this
      rw [this, map_scalarGSpin, map_mul, map_mul, map_inv, fst_fixEmbed]
      change _ = g * GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg (scalarGSpin _ c) * g⁻¹
      rw [map_scalarGSpin, (scalarGSpin_commute d.QW c g).symm.eq, mul_assoc, mul_inv_cancel,
        mul_one]
  · change _ ∈ splitCentralGSpin _
    change p₂ ∈ splitCentralGSpin _ at hp₂
    unfold splitCentralGSpin at hp₂ ⊢
    split_ifs at hp₂ ⊢
    · trivial
    · obtain ⟨c, rfl⟩ := hp₂
      refine ⟨c, GSpin.map_injective (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV ?_⟩
      have := congrArg d.snd (hα ((d.restrictFix x hx).pair (p₁, scalarGSpin _ c)))
      rw [snd_fixEmbed] at this
      rw [this, map_scalarGSpin, map_mul, map_mul, map_inv, snd_fixEmbed]
      change _ = d.incl g * GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV
        (scalarGSpin _ c) * (d.incl g)⁻¹
      rw [map_scalarGSpin, (scalarGSpin_commute d.QV c (d.incl g)).symm.eq, mul_assoc,
        mul_inv_cancel, mul_one]

variable [IsUltrametricDist F]

/-- **A twist-stable invariant domain in `G'_x`.** For a neighbourhood `N'` of `1` in `G'_x` there
is an open and closed, invariant, `A_{G'_x}`-stable `ω' ∋ 1`, every element of which is conjugate
into `N'` modulo `A_{G'_x}`, and which is stable under the twist by every `g ∈ GSpin(W)` with
`P(g)` commuting with `P(x)`: `ι(z₂) = diag(g) ι(z) diag(g)⁻¹`, `z ∈ ω' ⇒ z₂ ∈ ω'`.
Construction: `Ω` from `hc_exists_invariantClopen_nearCentral` for `G'_x`, and
`ω' = Ω ∩ α₀⁻¹(Ω)` for the twist `α₀` by one `g₀` with `det(P(g₀)|_{W'_x}) = -1` (`ω' = Ω` if
there is none).  A twist with `det = 1` is inner (`exists_conj_of_det_restrict_eq_one`), and the
determinant is `±1` and multiplicative, so every twist is inner or `α₀` composed with an inner
one. -/
theorem exists_twistStable_invariantClopen {N' : Set (d.restrictFix x hx).G}
    (hN' : N' ∈ 𝓝 (1 : (d.restrictFix x hx).G)) :
    ∃ ω' : Set (d.restrictFix x hx).G, IsInvariantClopen (d.restrictFix x hx) ω' ∧
      (1 : (d.restrictFix x hx).G) ∈ ω' ∧
      (∀ z ∈ ω', ∃ (a : ↥(d.restrictFix x hx).AG) (b : (d.restrictFix x hx).G),
        ((a : (d.restrictFix x hx).G))⁻¹ * (b * z * b⁻¹) ∈ N') ∧
      ∀ g : ↥(GSpin d.QW), Commute (specP d.QW g) (specP d.QW x) →
        ∀ z z₂ : (d.restrictFix x hx).G,
          d.fixEmbed hx z₂ = d.diag g * d.fixEmbed hx z * (d.diag g)⁻¹ → z ∈ ω' → z₂ ∈ ω' := by
  classical
  obtain ⟨Ω, ⟨hΩo, hΩc, hΩinv, hΩA⟩, hnear, hsmall⟩ :=
    hc_exists_invariantClopen_nearCentral (d.restrictFix x hx) hN'
  have h1Ω : (1 : (d.restrictFix x hx).G) ∈ Ω :=
    hnear 1 fun V hV => ⟨1, 1, by simpa using mem_of_mem_nhds hV⟩
  -- the restriction of `P(g)` to `W'_x` and its determinant
  have hm : ∀ g : ↥(GSpin d.QW), Commute (specP d.QW g) (specP d.QW x) →
      ∀ v ∈ fixedSub x, (specP d.QW g : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) v ∈ fixedSub x :=
    fun g hg => mapsTo_fixedSub_of_commute hg
  have hcomm_mul : ∀ a b : ↥(GSpin d.QW), Commute (specP d.QW a) (specP d.QW x) →
      Commute (specP d.QW b) (specP d.QW x) → Commute (specP d.QW (a * b)) (specP d.QW x) :=
    fun a b ha hb => by rw [map_mul]; exact ha.mul_left hb
  have hcomm_inv : ∀ a : ↥(GSpin d.QW), Commute (specP d.QW a) (specP d.QW x) →
      Commute (specP d.QW a⁻¹) (specP d.QW x) := fun a ha => by rw [map_inv]; exact ha.inv_left
  set D : ∀ g : ↥(GSpin d.QW), Commute (specP d.QW g) (specP d.QW x) → F := fun g hg =>
    LinearMap.det ((specP d.QW g : (Fin d.m → F) →ₗ[F] (Fin d.m → F)).restrict (hm g hg))
    with hD
  have hDsq : ∀ g hg, D g hg = 1 ∨ D g hg = -1 := fun g hg =>
    mul_self_eq_one_iff.mp (by rw [← sq]; exact d.det_restrict_sq_eq_one hx (hm g hg))
  have hDmul : ∀ a b ha hb, D (a * b) (hcomm_mul a b ha hb) = D a ha * D b hb :=
    fun a b ha hb => d.det_restrict_mul (hm a ha) (hm b hb) _
  have hinner : ∀ g hg, D g hg = 1 → ∃ c : (d.restrictFix x hx).G, ∀ w,
      d.fixEmbed hx (c * w * c⁻¹) = d.diag g * d.fixEmbed hx w * (d.diag g)⁻¹ :=
    fun g hg h1 => d.exists_conj_of_det_restrict_eq_one hx (hm g hg) h1
  by_cases hex : ∃ g₀ hg₀, D g₀ hg₀ ≠ 1
  · obtain ⟨g₀, hg₀, hD₀⟩ := hex
    have hD₀' : D g₀ hg₀ = -1 := (hDsq g₀ hg₀).resolve_left hD₀
    obtain ⟨α₀, hα₀c, hα₀⟩ := d.exists_twist_fixEmbed hx hg₀
    -- every twist is inner, or `α₀` after an inner one
    have hcases : ∀ (g : ↥(GSpin d.QW)) (hg : Commute (specP d.QW g) (specP d.QW x)),
        ∀ z z₂ : (d.restrictFix x hx).G,
        d.fixEmbed hx z₂ = d.diag g * d.fixEmbed hx z * (d.diag g)⁻¹ →
        (∃ c, z₂ = c * z * c⁻¹) ∨ ∃ c, z₂ = α₀ (c * z * c⁻¹) := by
      intro g hg z z₂ hz
      rcases hDsq g hg with h1 | h1
      · obtain ⟨c, hc⟩ := hinner g hg h1
        exact Or.inl ⟨c, d.fixEmbed_injective hx (by rw [hz, hc])⟩
      · have hh := hcomm_mul _ _ (hcomm_inv g₀ hg₀) hg
        have hDh : D (g₀⁻¹ * g) hh = 1 := by
          have e := hDmul g₀ (g₀⁻¹ * g) hg₀ hh
          have e' : D (g₀ * (g₀⁻¹ * g)) (hcomm_mul _ _ hg₀ hh) = D g hg := by
            simp only [hD, mul_inv_cancel_left]
          rw [e', h1, hD₀'] at e
          linear_combination e
        obtain ⟨c, hc⟩ := hinner _ hh hDh
        refine Or.inr ⟨c, d.fixEmbed_injective hx ?_⟩
        rw [hz, hα₀, hc]
        simp only [map_mul, map_inv]
        group
    have hD₀₀ : D (g₀ * g₀) (hcomm_mul _ _ hg₀ hg₀) = 1 := by
      rw [hDmul g₀ g₀ hg₀ hg₀, hD₀']; norm_num
    obtain ⟨c₂, hc₂⟩ := hinner (g₀ * g₀) (hcomm_mul _ _ hg₀ hg₀) hD₀₀
    have hαα : ∀ w, α₀ (α₀ w) = c₂ * w * c₂⁻¹ := fun w => d.fixEmbed_injective hx (by
      rw [hα₀, hα₀, hc₂]
      simp only [map_mul]
      group)
    refine ⟨Ω ∩ α₀ ⁻¹' Ω, ⟨hΩo.inter (hΩo.preimage hα₀c), hΩc.inter (hΩc.preimage hα₀c),
      fun b z hz => ⟨hΩinv b z hz.1, ?_⟩, fun a z hz => ⟨hΩA a z hz.1, ?_⟩⟩,
      ⟨h1Ω, ?_⟩, fun z hz => hsmall z hz.1, ?_⟩
    · change α₀ (b * z * b⁻¹) ∈ Ω
      rw [map_mul, map_mul, map_inv]
      exact hΩinv _ _ hz.2
    · change α₀ ((a : (d.restrictFix x hx).G) * z) ∈ Ω
      rw [map_mul]
      exact hΩA ⟨α₀ a, d.twist_mem_AG hx hα₀ a.2⟩ _ hz.2
    · change α₀ 1 ∈ Ω
      rw [map_one]; exact h1Ω
    · intro g hg z z₂ hz hzω
      rcases hcases g hg z z₂ hz with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · refine ⟨hΩinv c z hzω.1, ?_⟩
        change α₀ (c * z * c⁻¹) ∈ Ω
        rw [map_mul, map_mul, map_inv]
        exact hΩinv _ _ hzω.2
      · refine ⟨?_, ?_⟩
        · rw [map_mul, map_mul, map_inv]
          exact hΩinv _ _ hzω.2
        · change α₀ (α₀ (c * z * c⁻¹)) ∈ Ω
          rw [hαα]
          exact hΩinv _ _ (hΩinv _ _ hzω.1)
  · push Not at hex
    refine ⟨Ω, ⟨hΩo, hΩc, hΩinv, hΩA⟩, h1Ω, hsmall, fun g hg z z₂ hz hzω => ?_⟩
    obtain ⟨c, hc⟩ := hinner g hg (hex g hg)
    have : z₂ = c * z * c⁻¹ := d.fixEmbed_injective hx (by rw [hz, hc])
    rw [this]
    exact hΩinv c z hzω

end GGPData
