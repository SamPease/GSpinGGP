/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.TorusIntegral
import GSpinGGP.GGP.LeviEmbeddingTopology
import GSpinGGP.Foundations.OrthogonalSum

/-!
# Tori of `Γ(G,H)` along an isometric embedding

For an isometric embedding `j : W̃ → W` of a nondegenerate quadratic space, `μ = GSpin.map j`
carries the data attached to an element `x ∈ GSpin(W̃)` (Thesis §6.5) to those of `μ x`:

* `movedSub_map`, `det_movedSub_map`: `W''_{μx} = j(W''_x)`, and `P(μx) − 1` on it is conjugate to
  `P(x) − 1` on `W''_x`; hence `Δ(μx) = Δ(x)` (`GGPData.deltaGGP_map`).
* `mem_range_map_of_fixes_orth`: an element of `GSpin(W)` acting trivially on `j(W̃)^⊥` lies in the
  image of `μ` (its action on `j(W̃)` has determinant one, lift it through `P` and correct by a
  scalar).
* `centralizer_inf_fixerOf_map`: `T_{μx} = μ(T_x)` (`GGPData.torusOf_map`).
* `isSS_map_iff`: semisimplicity is detected by the squarefree minimal polynomial, which the
  injective algebra map `C(j)` preserves.
* `GGPData.torusMapEquiv`, `GGPData.isGammaElt_map_iff`, `GGPData.gammaCond_map_iff`: `T ≃ μ(T)` as
  topological groups, matching the scalars, so `x ∈ Γ(G̃,H̃) ↔ μ x ∈ Γ(G,H)`.
* `GGPData.gammaClassMap`: the induced map of torus classes `Γ(G̃,H̃)/conj → Γ(G,H)/conj`.
* `fixedSub_map_eq`, `equivalent_fixedSub_map_hypForm`: `W'_{μx} = j(W̃'_x) ⊕ j(W̃)^⊥`, and
  `W'_{μx} ≅ W̃'_x ⊥ Hᵐ` when `W ≅ Hᵐ ⊥ W̃` (the complement is hyperbolic by Witt cancellation).

Intended for `m_geom` of an induced character (Thesis Prop 7.4.1(i), Lemma 7.3.1): for a Levi
embedding `ι`, `j` is the embedding of the first space of the smaller datum into `W` (directly, or through
`W̃ ⊆ Ṽ` when the two factors are swapped).
-/

open MeasureTheory

namespace GSpinGGP

section GeneralField

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
  {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}

omit [FiniteDimensional K V₂] in
/-- `W''_{μx} = j(W''_x)`: on `v = j w + u` with `u ⊥ j(W̃)`, `P(μx) v − v = j(P(x) w − w)`. -/
theorem movedSub_map (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) (x : GSpin Q₁) :
    movedSub (GSpin.map j hj x) = (movedSub x).map j.toLinearMap := by
  ext v
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨w, u, rfl, hu⟩ := exists_orthogonal_decomp j hj y
    refine ⟨specP Q₁ x w - w, ⟨w, rfl⟩, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_add, LinearEquiv.coe_coe,
      specP_map_apply, specP_map_apply_of_orth j hj x hu, map_sub]
    rw [sub_self, add_zero]
    rfl
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨j w, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe, specP_map_apply]
    exact (map_sub j.toLinearMap _ _).symm

omit [FiniteDimensional K V₁] [FiniteDimensional K V₂] in
/-- `V''_{g x g⁻¹} = P(g)(V''_x)`. -/
theorem movedSub_conj (g x : GSpin Q₁) :
    movedSub (g * x * g⁻¹) = (movedSub x).map (specP Q₁ g : V₁ →ₗ[K] V₁) := by
  have hgg : ∀ w, specP Q₁ g (specP Q₁ g⁻¹ w) = w := fun w => by
    rw [← specP_mul_apply, mul_inv_cancel, map_one]; rfl
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨specP Q₁ x (specP Q₁ g⁻¹ w) - specP Q₁ g⁻¹ w, sub_mem_movedSub _, ?_⟩
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, map_sub,
      specP_mul_apply, hgg]
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨specP Q₁ g u, ?_⟩
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, map_sub,
      specP_mul_apply]
    rw [← specP_mul_apply g⁻¹, inv_mul_cancel, map_one]
    rfl

omit [FiniteDimensional K V₁] [FiniteDimensional K V₂] in
/-- `dim V''_{g x g⁻¹} = dim V''_x`. -/
theorem finrank_movedSub_conj (g x : GSpin Q₁) :
    Module.finrank K (movedSub (g * x * g⁻¹)) = Module.finrank K (movedSub x) := by
  rw [movedSub_conj]
  exact LinearEquiv.finrank_map_eq (specP Q₁ g) _

omit [FiniteDimensional K V₂] in
/-- `dim V''_{C(j) x} = dim V''_x` (`movedSub_map`). -/
theorem finrank_movedSub_map (hQ₁ : IsNondeg Q₁) (j : Q₁ →qᵢ Q₂) (x : GSpin Q₁) :
    Module.finrank K (movedSub (GSpin.map j hQ₁ x)) = Module.finrank K (movedSub x) := by
  rw [movedSub_map]
  exact (Submodule.equivMapOfInjective _ (injective_of_isNondeg j hQ₁) _).finrank_eq.symm

omit [FiniteDimensional K V₂] in
/-- `j(W̃)^⊥ ⊆ W'_{μx}`. -/
theorem mem_fixedSub_map_of_orth (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) (x : GSpin Q₁) {u : V₂}
    (hu : ∀ w, QuadraticMap.polar Q₂ (j w) u = 0) : u ∈ fixedSub (GSpin.map j hj x) := by
  rw [mem_fixedSub_iff]
  exact specP_map_apply_of_orth j hj x hu

omit [FiniteDimensional K V₂] in
/-- `j w ∈ W'_{μx} ↔ w ∈ W'_x`. -/
theorem map_mem_fixedSub_map_iff (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) (x : GSpin Q₁) (w : V₁) :
    j w ∈ fixedSub (GSpin.map j hj x) ↔ w ∈ fixedSub x := by
  rw [mem_fixedSub_iff, mem_fixedSub_iff, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    specP_map_apply]
  exact (injective_of_isNondeg j hj).eq_iff

omit [FiniteDimensional K V₂] in
/-- `det((P(μx) − 1)|_{W''_{μx}}) = det((P(x) − 1)|_{W''_x})`: the two maps are conjugate by
`j : W''_x ≃ W''_{μx}`. -/
theorem det_movedSub_map (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) (x : GSpin Q₁) :
    LinearMap.det (((specP Q₂ (GSpin.map j hj x) : V₂ →ₗ[K] V₂) - LinearMap.id).restrict
        (p := movedSub (GSpin.map j hj x)) (q := movedSub (GSpin.map j hj x))
        (fun v _ => LinearMap.mem_range_self _ v)) =
      LinearMap.det (((specP Q₁ x : V₁ →ₗ[K] V₁) - LinearMap.id).restrict
        (p := movedSub x) (q := movedSub x) (fun v _ => LinearMap.mem_range_self _ v)) := by
  set e : ↥(movedSub x) ≃ₗ[K] ↥(movedSub (GSpin.map j hj x)) :=
    (Submodule.equivMapOfInjective j.toLinearMap (injective_of_isNondeg j hj) (movedSub x)).trans
      (LinearEquiv.ofEq _ _ (movedSub_map j hj x).symm)
  have he : ∀ w, (e w : V₂) = j w := fun w => rfl
  rw [← LinearMap.det_conj _ e]
  congr 1
  refine LinearMap.ext fun w => ?_
  obtain ⟨w, rfl⟩ := e.surjective w
  apply Subtype.ext
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, he]
  change (((specP Q₂ (GSpin.map j hj x) : V₂ →ₗ[K] V₂) - LinearMap.id : V₂ →ₗ[K] V₂)
      (j (w : V₁))) = j ((((specP Q₁ x : V₁ →ₗ[K] V₁) - LinearMap.id : V₁ →ₗ[K] V₁) (w : V₁)))
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe, specP_map_apply,
    map_sub]

omit [FiniteDimensional K V₂] in
/-- `μ` maps the central scalars to the central scalars. -/
theorem map_scalarGSpin (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) (c : Kˣ) :
    GSpin.map j hj (scalarGSpin Q₁ c) = scalarGSpin Q₂ c := by
  apply Subtype.ext; apply Units.ext
  simp [scalarGSpin, GSpin.coe_map]

omit [FiniteDimensional K V₂] in
/-- The orthogonal complement of the image of an isometric embedding of a nondegenerate space
is a complement of the image. -/
theorem isCompl_range_orthogonal (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) :
    IsCompl (LinearMap.range j.toLinearMap)
      ((bform Q₂).orthogonal (LinearMap.range j.toLinearMap)) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨w, rfl⟩ hw
    have : w = 0 := (isNondeg_iff Q₁).1 hj w fun w' => by
      have := (LinearMap.BilinForm.mem_orthogonal_iff).1 hw (j w') ⟨w', rfl⟩
      rw [bform_comm, ← bform_isometry j w' w]; exact this
    simp [this]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    obtain ⟨w, u, rfl, hu⟩ := exists_orthogonal_decomp j hj v
    refine Submodule.add_mem_sup ⟨w, rfl⟩ ?_
    rintro _ ⟨w', rfl⟩
    change bform Q₂ (j w') u = 0
    have := hu w'
    rw [polar_eq_two_mul_bform] at this
    exact (mul_eq_zero.1 this).resolve_left (Invertible.ne_zero (2 : K))

/-- **An element acting trivially on `j(W̃)^⊥` comes from `GSpin(W̃)`.** `P(g)` preserves
`j(W̃) = (j(W̃)^⊥)^⊥`, its block there has determinant `det P(g) = 1`, so it is `P(h)` for some
`h ∈ GSpin(W̃)` (`gspin_specP_surjective_SO`); then `P(g) = P(μ h)` and `g (μ h)⁻¹` is a scalar
(`ker_specP`). -/
theorem mem_range_map_of_fixes_orth (hQ₂ : IsNondeg Q₂) (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁)
    {g : GSpin Q₂} (hg : ∀ u, (∀ w, QuadraticMap.polar Q₂ (j w) u = 0) → specP Q₂ g u = u) :
    g ∈ (GSpin.map j hj).range := by
  classical
  set Wt := LinearMap.range j.toLinearMap with hWt
  set R := (bform Q₂).orthogonal Wt with hR
  have hc := isCompl_range_orthogonal j hj
  set A : V₂ →ₗ[K] V₂ := (specP Q₂ g : V₂ →ₗ[K] V₂) with hA
  have hpolR : ∀ u ∈ R, ∀ w, QuadraticMap.polar Q₂ (j w) u = 0 := fun u hu w => by
    rw [polar_eq_two_mul_bform]
    have := (LinearMap.BilinForm.mem_orthogonal_iff).1 hu (j w) ⟨w, rfl⟩
    rw [this, mul_zero]
  have hAR : ∀ u ∈ R, A u = u := fun u hu => hg u (hpolR u hu)
  have hRA : ∀ v ∈ R, A v ∈ R := fun v hv => by rw [hAR v hv]; exact hv
  -- `A` preserves `Wt = R^⊥`
  have hAW : ∀ v ∈ Wt, A v ∈ Wt := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hc.codisjoint.eq_top ▸ Submodule.mem_top :
      A (j w) ∈ Wt ⊔ R)
    have hbR : ∀ a' ∈ Wt, bform Q₂ a' b = 0 := fun a' ha' =>
      (LinearMap.BilinForm.mem_orthogonal_iff).1 hb a' ha'
    have hb0 : b = 0 := by
      refine (isNondeg_iff Q₂).1 hQ₂ b fun v => ?_
      obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 (hc.codisjoint.eq_top ▸
        Submodule.mem_top : v ∈ Wt ⊔ R)
      rw [map_add, bform_comm Q₂ b a', hbR a' ha', zero_add]
      have hb'' : b = A (j w) - a := by rw [← hab]; abel
      rw [hb'', map_sub, LinearMap.sub_apply]
      have h1 : bform Q₂ (A (j w)) b' = bform Q₂ (j w) b' := by
        conv_lhs => rw [← hAR b' hb']
        exact bform_specP g _ _
      have h2 : bform Q₂ a b' = 0 := (LinearMap.BilinForm.mem_orthogonal_iff).1 hb' a ha
      rw [h1, h2, sub_zero]
      exact (LinearMap.BilinForm.mem_orthogonal_iff).1 hb' (j w) ⟨w, rfl⟩
    change A (j w) ∈ Wt
    rw [← hab, hb0, add_zero]; exact ha
  have hdetW : LinearMap.det (A.restrict hAW) = 1 := by
    have h1 := det_eq_det_restrict_mul_det_restrict hc hAW hRA
    have hRid : A.restrict hRA = LinearMap.id := by
      ext ⟨v, hv⟩; exact hAR v hv
    have hdA : LinearMap.det A = 1 := det_specP g
    rw [hRid, LinearMap.det_id, mul_one, hdA] at h1
    exact h1.symm
  obtain ⟨h, hh⟩ := exists_specP_map_eq_of_mapsTo_range hj j g hAW hdetW
  have hPeq : specP Q₂ (GSpin.map j hj h) = specP Q₂ g := by
    apply LinearEquiv.ext; intro v
    obtain ⟨w, u, rfl, hu⟩ := exists_orthogonal_decomp j hj v
    rw [map_add, map_add, hh, specP_map_apply_of_orth j hj h hu, hg u hu]
  obtain ⟨c, hc'⟩ : g * (GSpin.map j hj h)⁻¹ ∈ (scalarGSpin Q₂).range := by
    rw [← ker_specP hQ₂, MonoidHom.mem_ker, map_mul, map_inv, hPeq, mul_inv_cancel]
  refine ⟨scalarGSpin Q₁ c * h, ?_⟩
  rw [map_mul, map_scalarGSpin, hc', inv_mul_cancel_right]

end GeneralField

section OrthogonalComplement

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂]
  {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}

omit [FiniteDimensional K V₁] in
theorem mem_orthogonal_range_iff (j : Q₁ →qᵢ Q₂) {u : V₂} :
    u ∈ (bform Q₂).orthogonal (LinearMap.range j.toLinearMap) ↔
      ∀ w, QuadraticMap.polar Q₂ (j w) u = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h w => ?_, fun h n hn => ?_⟩
  · rw [polar_eq_two_mul_bform, show bform Q₂ (j w) u = 0 from h _ ⟨w, rfl⟩, mul_zero]
  · obtain ⟨w, rfl⟩ := hn
    have := h w
    rw [polar_eq_two_mul_bform] at this
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero

omit [FiniteDimensional K V₁] in
theorem fixedSub_one_top {V : Type*} [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    fixedSub (1 : GSpin Q) = ⊤ := by
  ext v
  simp [fixedSub]

/-- **`W'_{μx} = j(W̃'_x) ⊕ j(W̃)^⊥`** for `μ = GSpin.map j`. -/
theorem fixedSub_map_eq (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) (x : GSpin Q₁) :
    fixedSub (GSpin.map j hj x) =
      (fixedSub x).map j.toLinearMap ⊔ (bform Q₂).orthogonal (LinearMap.range j.toLinearMap) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨w, u, rfl, hu⟩ := exists_orthogonal_decomp j hj v
    have hu' : u ∈ fixedSub (GSpin.map j hj x) := mem_fixedSub_map_of_orth j hj x hu
    have hw : j w ∈ fixedSub (GSpin.map j hj x) := by
      simpa using (fixedSub (GSpin.map j hj x)).sub_mem hv hu'
    exact Submodule.add_mem_sup ⟨w, (map_mem_fixedSub_map_iff j hj x w).1 hw, rfl⟩
      ((mem_orthogonal_range_iff j).2 hu)
  · refine sup_le ?_ fun u hu => mem_fixedSub_map_of_orth j hj x ((mem_orthogonal_range_iff j).1 hu)
    rintro _ ⟨w, hw, rfl⟩
    exact (map_mem_fixedSub_map_iff j hj x w).2 hw

omit [FiniteDimensional K V₁] in
theorem disjoint_map_orthogonal_range (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) (S : Submodule K V₁) :
    Disjoint (S.map j.toLinearMap) ((bform Q₂).orthogonal (LinearMap.range j.toLinearMap)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨w, -, rfl⟩ hu
  have h := (mem_orthogonal_range_iff j).1 hu
  have : w = 0 := hj.1 w fun w' => by
    have h2 : QuadraticMap.polar Q₁ w w' = 0 := by
      rw [QuadraticMap.polar_comm]
      simpa [QuadraticMap.polar, ← map_add] using h w'
    rw [polar_eq_two_mul_bform] at h2
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  simp [this]

omit [FiniteDimensional K V₁] in
theorem bform_map_orthogonal_range (j : Q₁ →qᵢ Q₂) (S : Submodule K V₁) :
    ∀ a ∈ S.map j.toLinearMap, ∀ b ∈ (bform Q₂).orthogonal (LinearMap.range j.toLinearMap),
      bform Q₂ a b = 0 := by
  rintro _ ⟨w, -, rfl⟩ b hb
  exact (LinearMap.BilinForm.mem_orthogonal_iff.1 hb) _ ⟨w, rfl⟩

/-- **The fixed space of `μ x`**: `W'_{μx} ≅ W̃'_x ⊥ j(W̃)^⊥`. -/
theorem equivalent_fixedSub_map (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) (x : GSpin Q₁) :
    (Q₂.comp (fixedSub (GSpin.map j hj x)).subtype).Equivalent
      ((Q₁.comp (fixedSub x).subtype).prod
        (Q₂.comp ((bform Q₂).orthogonal (LinearMap.range j.toLinearMap)).subtype)) :=
  let e : (Q₁.comp (fixedSub x).subtype).IsometryEquiv
      (Q₂.comp ((fixedSub x).map j.toLinearMap).subtype) :=
    { toLinearEquiv := Submodule.equivMapOfInjective j.toLinearMap
        (injective_of_isNondeg j hj) (fixedSub x)
      map_app' := fun w => j.map_app w }
  ⟨(isoOfEq (fixedSub_map_eq j hj x)).trans
    ((orthSupIso (disjoint_map_orthogonal_range j hj _)
      (bform_map_orthogonal_range j _)).symm.trans
      (e.symm.prod (QuadraticMap.IsometryEquiv.refl _)))⟩

/-- `W ≅ W̃ ⊥ j(W̃)^⊥`. -/
theorem equivalent_prod_orthogonal_range (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) :
    Q₂.Equivalent (Q₁.prod
      (Q₂.comp ((bform Q₂).orthogonal (LinearMap.range j.toLinearMap)).subtype)) := by
  have h := equivalent_fixedSub_map j hj 1
  rw [map_one, fixedSub_one_top, fixedSub_one_top] at h
  have hT₁ : (Q₁.comp (⊤ : Submodule K V₁).subtype).IsometryEquiv Q₁ :=
    { toLinearEquiv := Submodule.topEquiv, map_app' := fun _ => rfl }
  have hT₂ : (Q₂.comp (⊤ : Submodule K V₂).subtype).IsometryEquiv Q₂ :=
    { toLinearEquiv := Submodule.topEquiv, map_app' := fun _ => rfl }
  exact QuadraticMap.Equivalent.trans ⟨hT₂.symm⟩
    (h.trans ⟨hT₁.prod (QuadraticMap.IsometryEquiv.refl _)⟩)

/-- **The complement of a Levi embedding is hyperbolic** (Witt cancellation, Tau Ceti
`equivalent_of_equivalent_prod`): if `W ≅ Hᵐ ⊥ W̃` then `j(W̃)^⊥ ≅ Hᵐ`. -/
theorem equivalent_orthogonal_range_hypForm (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) {m : ℕ}
    (h : Q₂.Equivalent ((hypForm K m).prod Q₁)) :
    (Q₂.comp ((bform Q₂).orthogonal (LinearMap.range j.toLinearMap)).subtype).Equivalent
      (hypForm K m) :=
  TauCeti.equivalent_of_equivalent_prod ((isNondeg_iff_nondegenerate Q₁).1 hj)
    ((equivalent_prod_orthogonal_range j hj).symm.trans
      (h.trans ⟨QuadraticMap.IsometryEquiv.prodComm _ _⟩))

/-- `W'_{μx} ≅ W̃'_x ⊥ Hᵐ` when `W ≅ Hᵐ ⊥ W̃`. -/
theorem equivalent_fixedSub_map_hypForm (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) (x : GSpin Q₁)
    {m : ℕ} (h : Q₂.Equivalent ((hypForm K m).prod Q₁)) :
    (Q₂.comp (fixedSub (GSpin.map j hj x)).subtype).Equivalent
      ((Q₁.comp (fixedSub x).subtype).prod (hypForm K m)) := by
  obtain ⟨e⟩ := equivalent_orthogonal_range_hypForm j hj h
  exact (equivalent_fixedSub_map j hj x).trans ⟨(QuadraticMap.IsometryEquiv.refl _).prod e⟩

end OrthogonalComplement

section General

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
  [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
  {Q₁ : QuadraticForm F V₁} {Q₂ : QuadraticForm F V₂}

/-- **`T_{μx} = μ(T_x)`** for the tori `centralizer {x} ⊓ fixer(W'_x)` (`torusOf`): an element of
`T_{μx}` fixes `j(W̃)^⊥ ⊆ W'_{μx}`, so it lies in the image of `μ` (`mem_range_map_of_fixes_orth`),
and `W'_{μx} = j(W'_x) ⊕ j(W̃)^⊥`. -/
theorem centralizer_inf_fixerOf_map (hQ₂ : IsNondeg Q₂) (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁)
    (x : GSpin Q₁) :
    Subgroup.centralizer {GSpin.map j hj x} ⊓ fixerOf Q₂ (fixedSub (GSpin.map j hj x)) =
      (Subgroup.centralizer {x} ⊓ fixerOf Q₁ (fixedSub x)).map (GSpin.map j hj) := by
  have hinj := GSpin.map_injective j hj
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_map]
  constructor
  · rintro ⟨hc, hf⟩
    obtain ⟨h, rfl⟩ := mem_range_map_of_fixes_orth hQ₂ j hj (g := g) fun u hu =>
      hf u (mem_fixedSub_map_of_orth j hj x hu)
    refine ⟨h, ⟨hinj (by rw [map_mul, map_mul]; exact hc), fun w hw => ?_⟩, rfl⟩
    have := hf (j w) ((map_mem_fixedSub_map_iff j hj x w).2 hw)
    rw [specP_map_apply] at this
    exact isometry_injective j hj this
  · rintro ⟨h, ⟨hc, hf⟩, rfl⟩
    refine ⟨hc.map (GSpin.map j hj), fun v hv => ?_⟩
    obtain ⟨w, u, rfl, hu⟩ := exists_orthogonal_decomp j hj v
    have hu' := mem_fixedSub_map_of_orth j hj x hu
    have hw : j w ∈ fixedSub (GSpin.map j hj x) := by
      have := (fixedSub (GSpin.map j hj x)).sub_mem hv hu'
      rwa [add_sub_cancel_right] at this
    rw [map_add, specP_map_apply, hf w ((map_mem_fixedSub_map_iff j hj x w).1 hw),
      specP_map_apply_of_orth j hj h hu]

/-- `C(j)` preserves and reflects semisimplicity (same minimal polynomial). -/
theorem isSS_map_iff (j : Q₁ →qᵢ Q₂) (hj : IsNondeg Q₁) (a : CliffordAlgebra Q₁) :
    IsSS F (CliffordAlgebra.map j a) ↔ IsSS F a := by
  rw [isSS_iff_squarefree_minpoly, isSS_iff_squarefree_minpoly,
    minpoly.algHom_eq _ (map_injective_of_injective j (isometry_injective j hj))]

end General

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d d' : GGPData F} (j : d'.QW →qᵢ d.QW)

/-- `T_{μx} = μ(T_x)` for `μ = GSpin.map j`, `j : W̃ → W`. -/
theorem torusOf_map (x : ↥(GSpin d'.QW)) :
    d.torusOf (GSpin.map j d'.nondeg x) = (d'.torusOf x).map (GSpin.map j d'.nondeg) :=
  centralizer_inf_fixerOf_map d.nondeg j d'.nondeg x

/-- `Δ(μx) = Δ(x)`. -/
theorem deltaGGP_map (x : ↥(GSpin d'.QW)) :
    deltaGGP d (GSpin.map j d'.nondeg x) = deltaGGP d' x := by
  unfold deltaGGP
  rw [det_movedSub_map]

/-- `GSpin.map j` restricted to a subgroup `T`, as an isomorphism of topological groups onto
its image (`GSpin.isClosedEmbedding_map`). -/
noncomputable def torusMapEquiv (T : Subgroup ↥(GSpin d'.QW)) :
    ↥T ≃ₜ* ↥(T.map (GSpin.map j d'.nondeg)) where
  toMulEquiv := T.equivMapOfInjective _ (GSpin.map_injective j d'.nondeg)
  continuous_toFun := by
    have hc := (GSpin.isClosedEmbedding_map j d'.nondeg).continuous
    exact (hc.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    have hi := (GSpin.isClosedEmbedding_map j d'.nondeg).isInducing
    refine Continuous.subtype_mk (hi.continuous_iff.2 ?_) _
    exact continuous_subtypeVal.congr fun t =>
      (congrArg Subtype.val ((T.equivMapOfInjective _
        (GSpin.map_injective j d'.nondeg)).apply_symm_apply t)).symm

theorem coe_torusMapEquiv (T : Subgroup ↥(GSpin d'.QW)) (t : ↥T) :
    ((torusMapEquiv j T t : ↥(T.map (GSpin.map j d'.nondeg))) : ↥(GSpin d.QW)) =
      GSpin.map j d'.nondeg t :=
  rfl

/-- `torusMapEquiv` carries the scalars of `T` onto the scalars of `μ(T)`. -/
theorem scalarsIn_map_torusMapEquiv (T : Subgroup ↥(GSpin d'.QW)) :
    (d'.scalarsIn T).map (torusMapEquiv j T).toMulEquiv.toMonoidHom =
      d.scalarsIn (T.map (GSpin.map j d'.nondeg)) := by
  ext t
  simp only [Subgroup.mem_map, scalarsIn, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
  constructor
  · rintro ⟨s, ⟨c, hc⟩, rfl⟩
    exact ⟨c, by rw [← map_scalarGSpin j d'.nondeg, hc]; rfl⟩
  · rintro ⟨c, hc⟩
    obtain ⟨t', ht', ht⟩ := t.property
    refine ⟨⟨t', ht'⟩, ⟨c, GSpin.map_injective j d'.nondeg ?_⟩, Subtype.ext ht⟩
    rw [map_scalarGSpin, hc, ← ht]

/-- `T(F)/A(F)` is compact iff `μ(T)(F)/A(F)` is (they are isomorphic topological groups). -/
theorem compactSpace_torusQuot_map_iff (T : Subgroup ↥(GSpin d'.QW)) :
    CompactSpace (d.TorusQuot (T.map (GSpin.map j d'.nondeg))) ↔ CompactSpace (d'.TorusQuot T) := by
  let E := (torusMapEquiv j T).quotientCongr _ _ (scalarsIn_map_torusMapEquiv j T)
  exact ⟨fun _ => E.symm.toHomeomorph.compactSpace, fun _ => E.toHomeomorph.compactSpace⟩

/-- `μ x ∈ Γ(G,H) ↔ x ∈ Γ(G̃,H̃)`. -/
theorem isGammaElt_map_iff (x : ↥(GSpin d'.QW)) :
    d.IsGammaElt (GSpin.map j d'.nondeg x) ↔ d'.IsGammaElt x := by
  have hinj := GSpin.map_injective j d'.nondeg
  unfold IsGammaElt
  rw [torusOf_map, compactSpace_torusQuot_map_iff, GSpin.coe_map, isSS_map_iff j d'.nondeg]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h a ha b hb
    have := h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact hinj (by simpa only [map_mul] using this.eq)
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (h a ha b hb).map _

/-- The condition `t ∈ T_♮` of `gammaIntegrand` is transported by `μ`. -/
theorem gammaCond_map_iff (T : Subgroup ↥(GSpin d'.QW)) (t : ↥(GSpin d'.QW)) :
    (d.IsGammaElt (GSpin.map j d'.nondeg t) ∧
        d.torusOf (GSpin.map j d'.nondeg t) = T.map (GSpin.map j d'.nondeg)) ↔
      (d'.IsGammaElt t ∧ d'.torusOf t = T) := by
  rw [isGammaElt_map_iff, torusOf_map,
    (Subgroup.map_injective (GSpin.map_injective j d'.nondeg)).eq_iff]

/-- The image `T ↦ μ(T)` of a torus of `Γ(G̃,H̃)` under `μ = GSpin.map j`. -/
noncomputable def gammaTorusMap (T : d'.GammaTorus) : d.GammaTorus :=
  ⟨T.val.map (GSpin.map j d'.nondeg), by
    obtain ⟨x, hx, hxT⟩ := T.property
    exact ⟨GSpin.map j d'.nondeg x, (isGammaElt_map_iff j x).2 hx, by rw [torusOf_map, hxT]⟩⟩

/-- `μ(gTg⁻¹) = μ(g) μ(T) μ(g)⁻¹`. -/
theorem map_conj_map (T : Subgroup ↥(GSpin d'.QW)) (g : ↥(GSpin d'.QW)) :
    (T.map (MulAut.conj g).toMonoidHom).map (GSpin.map j d'.nondeg) =
      (T.map (GSpin.map j d'.nondeg)).map (MulAut.conj (GSpin.map j d'.nondeg g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext t
  simp [MulAut.conj_apply]

/-- **The map of torus classes** `Γ(G̃,H̃)/conj → Γ(G,H)/conj`, `[T] ↦ [GSpin.map j (T)]`, for an
isometric embedding `j : W̃ → W`. -/
noncomputable def gammaClassMap (j : d'.QW →qᵢ d.QW) : GammaClass d' → GammaClass d :=
  Quot.map (gammaTorusMap j) fun _ _ ⟨g, hg⟩ =>
    ⟨GSpin.map j d'.nondeg g, by
      change Subgroup.map _ _ = _
      rw [hg, map_conj_map]; rfl⟩

theorem gammaClassMap_mk (T : d'.GammaTorus) :
    gammaClassMap j (Quot.mk _ T) = Quot.mk _ (gammaTorusMap j T) :=
  rfl

end GGPData

end GSpinGGP
