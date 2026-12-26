/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.NilRegGammaFinite
import GSpinGGP.TraceFormula.LuoTransfer
import GSpinGGP.GGP.OrbitSpecQd
import GSpinGGP.GGP.FixDescent
import GSpinGGP.GGP.LeviLie

/-!
# The orbit `O_x` at `Γ`-elements: uniqueness

For `x ∈ Γ(G,H)` at most one regular nilpotent orbit of `𝔤_x` under `G_x(F)` contains an element
satisfying Luo's recipe `OrbitSpec d x` (Luo §7.1), so `orbitChoice d x` is that orbit whenever
one exists (`orbitSpec_orbit_unique_of_isGammaElt`, `orbitChoice_eq_of_orbitSpec`), and the zero
orbit otherwise (`orbitChoice_eq_of_not_exists`).  This is the group form of
`orbitSpecAt_orbit_unique`; it follows from `exists_conj_of_isRegularNil_diag`.

# Compatibility with the descent to the fixed space

For a `Γ`-element `y'` of the datum `d' = d.restrictFix x hx` on the fixed spaces of `x`, and
`u ∈ T_x` with `W'_u = W'_x` such that `μ(y') u ∈ Γ(G,H)` (`μ = GSpin.map (fixIsoW x)`), the map
`Φ = C(fixIsoW) × C(fixIsoV)` carries the elements of `orbitChoice d' y'` onto those of
`orbitChoice d (μ(y') u)` (`image_orbitChoice_fixMap_mul`).  Ingredients: nilpotent elements of
`𝔤_{μ(y')u}` lift along `Φ` (`exists_lift_of_isNilpotent`), regularity is read off the
`so`-centralizers of the two fixed-space blocks (`isRegularNil_diag_iff`, `isRegularNil_map_iff`),
and the recipe transfers along isometric embeddings (`SingleBlock.isInOrbitNu_map_iff`,
`orbitSpec_fixMap_mul_iff`).
-/

noncomputable section

open Module CliffordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- Conjugation by `G_x(F)` preserves `𝔤_x`. -/
theorem conj_mem_lieCentralizer_diag (x : ↥(GSpin d.QW)) {g : d.ambientˣ}
    (hg : g ∈ grpCentralizer d.G ((d.diag x : d.G) : d.ambientˣ)) {Y : d.ambient}
    (hY : Y ∈ lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)) :
    (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈
      lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient) :=
  conj_mem_lieCentralizer d.conj_mem_lie_of_mem hg hY

/-- Every element of a regular nilpotent orbit of `𝔤_x` is regular nilpotent. -/
theorem isRegularNil_of_mem_nilOrbitSet_diag (x : ↥(GSpin d.QW))
    {O : NilOrbit (grpCentralizer d.G ((d.diag x : d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient))}
    (hO : O ∈ NilReg _ _) {Y : ↥(lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) :
      d.ambient))} (hY : Y ∈ nilOrbitSet O) :
    IsRegularNil (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient))
      (Y : d.ambient) := by
  obtain ⟨hn, hYO⟩ := hY
  exact (mk_mem_nilReg_iff (fun g hg Z hZ => d.conj_mem_lieCentralizer_diag x hg hZ)
    ⟨Y, Y.2, hn⟩).1 (hYO ▸ hO)

/-- **Two regular nilpotent elements of `𝔤_x` meeting Luo's recipe are `G_x(F)`-conjugate**,
`x ∈ Γ(G,H)`: on the factor tested by `OrbitSpec` both lie in `O_ν` (`V'_x`) resp. `O_{−ν}`
(`W'_x`); the other factor is odd-dimensional, and an even factor of dimension `≤ 2` imposes
nothing (`exists_conj_of_isRegularNil_diag`). -/
theorem exists_conj_of_orbitSpec {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) {Y Y' : d.ambient}
    (hY : IsRegularNil (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)) Y)
    (hY' : IsRegularNil (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)) Y')
    (hYs : OrbitSpec d x Y) (hY's : OrbitSpec d x Y') :
    ∃ γ ∈ grpCentralizer d.G ((d.diag x : d.G) : d.ambientˣ),
      ((γ : d.ambientˣ) : d.ambient) * Y * ((γ⁻¹ : d.ambientˣ) : d.ambient) = Y' := by
  have hν : (d.ν : F) ≠ 0 := d.ν.ne_zero
  have hfin := d.finrank_prod_top (fixedSub x)
  have hUe := prod_top_eq_fixedSub_incl d x
  refine d.exists_conj_of_isRegularNil_diag hx hY hY' (neg_ne_zero.2 hν) hν
    (fun he h4 => ?_) (fun he h4 => ?_)
  · have hnot : ¬ (Even (finrank F ↥((fixedSub x).prod (⊤ : Submodule F d.Z))) ∧
        4 ≤ finrank F ↥((fixedSub x).prod (⊤ : Submodule F d.Z))) := fun h => by
      obtain ⟨k, hk⟩ := he
      obtain ⟨j, hj⟩ := h.1
      omega
    unfold OrbitSpec at hYs hY's
    simp only [hnot, he, h4, and_self, ↓reduceIte] at hYs hY's
    exact ⟨hYs, hY's⟩
  · rw [← hUe] at he h4 ⊢
    unfold OrbitSpec at hYs hY's
    simp only [he, h4, and_self, ↓reduceIte] at hYs hY's
    exact ⟨hYs, hY's⟩

/-- **At most one regular nilpotent orbit of `𝔤_x` meets Luo's recipe** (Luo §7.1), for
`x ∈ Γ(G,H)`: two regular nilpotent `G_x(F)`-orbits of `𝔤_x` containing elements satisfying
`OrbitSpec d x` coincide (`exists_conj_of_orbitSpec`).  Group form of `orbitSpecAt_orbit_unique`. -/
theorem orbitSpec_orbit_unique_of_isGammaElt {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    (O₁ O₂ : NilOrbit (grpCentralizer d.G ((d.diag x : d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)))
    (h₁ : O₁ ∈ NilReg _ _) (h₂ : O₂ ∈ NilReg _ _)
    (hX₁ : ∃ X ∈ nilOrbitSet O₁, OrbitSpec d x (X : d.ambient))
    (hX₂ : ∃ X ∈ nilOrbitSet O₂, OrbitSpec d x (X : d.ambient)) : O₁ = O₂ := by
  obtain ⟨Y, hYO, hYs⟩ := hX₁
  obtain ⟨Y', hY'O, hY's⟩ := hX₂
  obtain ⟨γ, hγ, hγY⟩ := d.exists_conj_of_orbitSpec hx
    (d.isRegularNil_of_mem_nilOrbitSet_diag x h₁ hYO)
    (d.isRegularNil_of_mem_nilOrbitSet_diag x h₂ hY'O) hYs hY's
  obtain ⟨hn, rfl⟩ := hYO
  obtain ⟨hn', rfl⟩ := hY'O
  exact Quotient.sound ⟨γ, hγ, hγY⟩

/-- **`orbitChoice d x` is the orbit selected by Luo's recipe**, for `x ∈ Γ(G,H)`: if a regular
nilpotent orbit `O` of `𝔤_x` contains an element satisfying `OrbitSpec d x`, then
`orbitChoice d x = O` (`orbitSpec_orbit_unique_of_isGammaElt`). -/
theorem orbitChoice_eq_of_orbitSpec {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x)
    {O : NilOrbit (grpCentralizer d.G ((d.diag x : d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient))}
    (hO : O ∈ NilReg _ _) (hX : ∃ X ∈ nilOrbitSet O, OrbitSpec d x (X : d.ambient)) :
    orbitChoice d x = O := by
  have h : ∃ O ∈ NilReg (grpCentralizer d.G (d.diag x : d.ambientˣ))
      (lieCentralizer d.lie (((d.diag x : d.ambientˣ)) : d.ambient)),
      ∃ X ∈ nilOrbitSet O, OrbitSpec d x (X : d.ambient) := ⟨O, hO, hX⟩
  have e : orbitChoice d x = h.choose := by
    unfold orbitChoice
    exact dite_eq_left_of_eq_true (eq_true h)
  rw [e]
  exact d.orbitSpec_orbit_unique_of_isGammaElt hx _ _ h.choose_spec.1 hO h.choose_spec.2 hX

/-- In the junk case (no regular nilpotent orbit of `𝔤_x` meets Luo's recipe), `orbitChoice d x`
is the zero orbit. -/
theorem orbitChoice_eq_of_not_exists (x : ↥(GSpin d.QW))
    (h : ¬ ∃ O ∈ NilReg (grpCentralizer d.G ((d.diag x : d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)),
      ∃ X ∈ nilOrbitSet O, OrbitSpec d x (X : d.ambient)) :
    orbitChoice d x =
      Quotient.mk (nilSetoid _ _) ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩ := by
  unfold orbitChoice
  exact dite_eq_right_of_eq_false (eq_false h)

end GGPData

/-! ## Transport along an isometric embedding -/

section Transport

variable {K : Type*} [Field K] [Invertible (2 : K)]

section SoCent

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
  {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}

omit [FiniteDimensional K V₁] [FiniteDimensional K V₂] in
/-- Conjugation by an isometry `e` intertwining `N₁` and `N₂` maps `so(V₁)_{N₁}` into
`so(V₂)_{N₂}`. -/
theorem conj_mem_soCent_of_isometryEquiv (e : Q₁.IsometryEquiv Q₂) {N₁ : Module.End K V₁}
    {N₂ : Module.End K V₂} (h : ∀ v, e (N₁ v) = N₂ (e v)) {M : Module.End K V₁}
    (hM : M ∈ soCent Q₁ N₁) : e.toLinearEquiv.conj M ∈ soCent Q₂ N₂ := by
  obtain ⟨hMs, hMN⟩ := mem_soCent.1 hM
  set τ := e.toLinearEquiv
  have hb : ∀ a c, bform Q₂ (τ a) (τ c) = bform Q₁ a c := fun a c =>
    bform_isometry e.toIsometry a c
  have h' : ∀ v, τ (N₁ v) = N₂ (τ v) := h
  have hc : ∀ v, τ.conj M v = τ (M (τ.symm v)) := fun v => rfl
  refine mem_soCent.2 ⟨fun a b => ?_, LinearMap.ext fun v => ?_⟩
  · obtain ⟨a', rfl⟩ := τ.surjective a
    obtain ⟨b', rfl⟩ := τ.surjective b
    rw [hc, hc, τ.symm_apply_apply, τ.symm_apply_apply, hb, hb]
    exact hMs a' b'
  · obtain ⟨w, rfl⟩ := τ.surjective v
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← h', hc, hc, τ.symm_apply_apply,
      τ.symm_apply_apply, ← h']
    exact congrArg τ (LinearMap.congr_fun hMN w)

omit [FiniteDimensional K V₁] in
/-- `dim so(V₁)_{N₁} ≤ dim so(V₂)_{N₂}` for an isometry intertwining `N₁` and `N₂`. -/
theorem finrank_soCent_le_of_isometryEquiv (e : Q₁.IsometryEquiv Q₂) {N₁ : Module.End K V₁}
    {N₂ : Module.End K V₂} (h : ∀ v, e (N₁ v) = N₂ (e v)) :
    Module.finrank K ↥(soCent Q₁ N₁) ≤ Module.finrank K ↥(soCent Q₂ N₂) := by
  let f : ↥(soCent Q₁ N₁) →ₗ[K] ↥(soCent Q₂ N₂) :=
    e.toLinearEquiv.conj.toLinearMap.restrict fun M hM => conj_mem_soCent_of_isometryEquiv e h hM
  exact LinearMap.finrank_le_finrank_of_injective (f := f) fun a b hab =>
    Subtype.ext (e.toLinearEquiv.conj.injective (congrArg Subtype.val hab))

/-- **`dim so(V)_N` is invariant under isometries**: `dim so(V₂)_{N₂} = dim so(V₁)_{N₁}` for an
isometry `e : V₁ ≅ V₂` with `e N₁ = N₂ e`. -/
theorem finrank_soCent_eq_of_isometryEquiv (e : Q₁.IsometryEquiv Q₂) {N₁ : Module.End K V₁}
    {N₂ : Module.End K V₂} (h : ∀ v, e (N₁ v) = N₂ (e v)) :
    Module.finrank K ↥(soCent Q₂ N₂) = Module.finrank K ↥(soCent Q₁ N₁) := by
  refine le_antisymm (finrank_soCent_le_of_isometryEquiv e.symm fun v => ?_)
    (finrank_soCent_le_of_isometryEquiv e h)
  apply e.toLinearEquiv.injective
  change e (e.symm (N₂ v)) = e (N₁ (e.symm v))
  rw [h, QuadraticMap.IsometryEquiv.apply_symm_apply, QuadraticMap.IsometryEquiv.apply_symm_apply]

end SoCent

variable {V' V : Type*} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q' : QuadraticForm K V'} {Q : QuadraticForm K V}

omit [FiniteDimensional K V] in
/-- `dim so(A)_{N|_A} = dim so(A')_{N'|_{A'}}` for `A = j(A')`, `j` an isometric embedding with
`N j = j N'` on `A'`. -/
theorem finrank_soCent_restrict_eq (j : Q' →qᵢ Q) (hj : Function.Injective j)
    {A' : Submodule K V'} {A : Submodule K V} (hAeq : A = A'.map j.toLinearMap)
    {N' : Module.End K V'} {N : Module.End K V} (hN' : ∀ a ∈ A', N' a ∈ A')
    (hN : ∀ a ∈ A, N a ∈ A) (hint : ∀ a ∈ A', N (j a) = j (N' a)) :
    Module.finrank K ↥(soCent (Q.comp A.subtype) (N.restrict hN)) =
      Module.finrank K ↥(soCent (Q'.comp A'.subtype) (N'.restrict hN')) := by
  subst hAeq
  exact finrank_soCent_eq_of_isometryEquiv
    { toLinearEquiv := Submodule.equivMapOfInjective j.toLinearMap hj A'
      map_app' := fun v => j.map_app v }
    fun a => Subtype.ext (hint a a.2).symm

/-- **Elements of `so_Cliff(V)` supported on the image of an isometric embedding come from
`so_Cliff(V')`**: if `ad Z` kills `j(V')^⊥` and maps `j(V')` into itself, then `Z = C(j) Z'` with
`Z' ∈ so_Cliff(V')` and `ad Z ∘ j = j ∘ ad Z'` (`exists_mem_soSub_adV_eq`, `adV_map_apply`). -/
theorem exists_map_eq_of_adV (j : Q' →qᵢ Q) (hinj : Function.Injective j) (hQ' : IsNondeg Q')
    (hQ : IsNondeg Q) {Z : CliffordAlgebra Q} (hZ : Z ∈ soSub Q)
    (hker : ∀ u, (∀ w', QuadraticMap.polar Q (j w') u = 0) → adV Q Z u = 0)
    (hrange : ∀ w', adV Q Z (j w') ∈ LinearMap.range j.toLinearMap) :
    ∃ Z' ∈ soSub Q', CliffordAlgebra.map j Z' = Z ∧ ∀ w', adV Q Z (j w') = j (adV Q' Z' w') := by
  let e := LinearEquiv.ofInjective j.toLinearMap hinj
  let M : Module.End K V' := e.symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range j.toLinearMap) (adV Q Z ∘ₗ j.toLinearMap) hrange
  have hM : ∀ w', j (M w') = adV Q Z (j w') := fun w' =>
    congrArg Subtype.val (e.apply_symm_apply ⟨adV Q Z (j w'), hrange w'⟩)
  have hMs : ∀ a b, bform Q' (M a) b = -bform Q' a (M b) := fun a b => by
    rw [← bform_isometry j (M a) b, ← bform_isometry j a (M b), hM, hM]
    exact bform_adV hZ.1 _ _
  obtain ⟨Z', hZ', hZM⟩ := exists_mem_soSub_adV_eq hQ' M hMs
  have hint : ∀ w', adV Q Z (j w') = j (adV Q' Z' w') := fun w' => by rw [hZM, hM]
  refine ⟨Z', hZ', eq_of_mem_soSub_of_adV_eq hQ (map_mem_soSub hQ' j hZ') hZ
    (LinearMap.ext fun v => ?_), hint⟩
  obtain ⟨w, u, rfl, hu⟩ := exists_orthogonal_decomp j hQ' v
  rw [adV_map_apply j hZ'.1 w hu, map_add, hker u hu, add_zero, hint]

omit [FiniteDimensional K V'] [FiniteDimensional K V] in
/-- `ad (C(j) Z') ∘ j = j ∘ ad Z'` for `Z' ∈ gspin(V')`. -/
theorem adV_map_apply_isometry (j : Q' →qᵢ Q) {Z' : CliffordAlgebra Q'} (hZ' : Z' ∈ gspin Q')
    (w : V') : adV Q (CliffordAlgebra.map j Z') (j w) = j (adV Q' Z' w) := by
  have := adV_map_apply j hZ' w (u := 0) fun _ => by simp
  rwa [add_zero] at this

end Transport

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

section Factor

variable {V' V : Type*} [AddCommGroup V'] [Module F V'] [FiniteDimensional F V']
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {Q' : QuadraticForm F V'} {Q : QuadraticForm F V}

/-- **Lifting a nilpotent centralizing element along an isometric embedding**: for `j : V' ↪ V`,
`g' ∈ GSpin(V')`, `g ∈ GSpin(V)` with `P(g) j = j P(g')`, `V = W'_g ⊥ W''_g` and
`W'_g ⊆ j(V')`, a nilpotent `Z ∈ gspin(V)_g` killing `W''_g` is `C(j) Z'` for a nilpotent
`Z' ∈ gspin(V')_{g'}`. -/
theorem exists_lift_factor (j : Q' →qᵢ Q) (hQ' : IsNondeg Q') (hQ : IsNondeg Q) (g' : GSpin Q')
    (g : GSpin Q) (hgj : ∀ w, specP Q g (j w) = j (specP Q' g' w))
    (hc : IsCompl (fixedSub g) ((bform Q).orthogonal (fixedSub g)))
    (hfix : fixedSub g ≤ LinearMap.range j.toLinearMap) {Z : CliffordAlgebra Q}
    (hZ : Z ∈ lieCentralizer (gspin Q) ((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))
    (hn : IsNilpotent Z) (hB : ∀ b ∈ (bform Q).orthogonal (fixedSub g), adV Q Z b = 0) :
    ∃ Z' ∈ lieCentralizer (gspin Q') ((g' : (CliffordAlgebra Q')ˣ) : CliffordAlgebra Q'),
      IsNilpotent Z' ∧ CliffordAlgebra.map j Z' = Z := by
  have hinj := injective_of_isNondeg j hQ'
  obtain ⟨hZg, hZc⟩ := mem_lieCentralizer.mp hZ
  have hZs := mem_soSub_of_isNilpotent hZg hn
  obtain ⟨hA, -⟩ := finrank_lieCentralizer_fixed hQ g hc hZ
  have hker : ∀ u, (∀ w', QuadraticMap.polar Q (j w') u = 0) → adV Q Z u = 0 := by
    intro u hu
    refine hB u fun a ha => ?_
    obtain ⟨w', rfl⟩ := hfix ha
    have h2 := hu w'
    rw [polar_eq_two_mul_bform] at h2
    exact (mul_eq_zero.mp h2).resolve_left (Invertible.ne_zero 2)
  have hrange : ∀ w', adV Q Z (j w') ∈ LinearMap.range j.toLinearMap := by
    intro w'
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := j w'))
    rw [← hab, map_add, hB b hb, add_zero]
    exact hfix (hA a ha)
  obtain ⟨Z', hZ's, rfl, hint⟩ := exists_map_eq_of_adV j hinj hQ' hQ hZs hker hrange
  -- `Z'` commutes with `g'`
  have hPc := (commute_iff_adV hQ g hZg).mp hZc
  have hc' : (specP Q' g' : Module.End F V') * adV Q' Z' =
      adV Q' Z' * (specP Q' g' : Module.End F V') := by
    refine LinearMap.ext fun w => hinj ?_
    have e := LinearMap.congr_fun hPc (j w)
    simp only [mul_apply_eq_comp, LinearEquiv.coe_coe] at e ⊢
    rw [← hgj, ← hint, e, hgj, hint]
  have hnV : IsNilpotent (adV Q' Z') := by
    obtain ⟨k, hk⟩ := isNilpotent_adV hZg hn
    refine ⟨k, LinearMap.ext fun w => hinj ?_⟩
    have := (SingleBlock.pow_apply_of_intertwine j (U₁ := ⊤) (N := adV Q' Z')
      (N₂ := adV Q (CliffordAlgebra.map j Z')) (fun u _ => (hint u).symm) (fun _ _ => trivial)
      k (Submodule.mem_top (x := w))).1
    rw [← this, hk]
    simp
  exact ⟨Z', mem_lieCentralizer.mpr ⟨hZ's.1, (commute_iff_adV hQ' g' hZ's.1).mpr hc'⟩,
    isNilpotent_of_isNilpotent_adV hQ' hZ's hnV, rfl⟩

end Factor

variable (d : GGPData F)

/-! ## Regularity at `Γ`-elements through the fixed spaces -/

/-- **Regular nilpotent elements of `𝔤_x` at `x ∈ Γ(G,H)`**: a nilpotent `Y ∈ 𝔤_x` is regular iff
`dim so(W'_x)_{Y|_{W'_x}} = ⌊dim W'_x/2⌋` and `dim so(V'_x)_{Y|_{V'_x}} = ⌊dim V'_x/2⌋`
(`isRegularNil_diag_factors`, `finrank_soCent_fixed_eq_of_forall_le`; conversely
`exists_nilReg_of_sides`, the moved part being a torus). -/
theorem isRegularNil_diag_iff {x : ↥(GSpin d.QW)} (hx : d.IsGammaElt x) {Y : d.ambient}
    (hY : Y ∈ lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient))
    (hn : IsNilpotent Y)
    (hA : ∀ a ∈ fixedSub x, adV d.QW Y.1 a ∈ fixedSub x)
    (hAV : ∀ a ∈ fixedSub (d.incl x), adV d.QV Y.2 a ∈ fixedSub (d.incl x)) :
    IsRegularNil (lieCentralizer d.lie (((d.diag x : d.G) : d.ambientˣ) : d.ambient)) Y ↔
      finrank F ↥(soCent (d.QW.comp (fixedSub x).subtype) ((adV d.QW Y.1).restrict hA)) =
          finrank F ↥(fixedSub x) / 2 ∧
        finrank F ↥(soCent (d.QV.comp (fixedSub (d.incl x)).subtype)
          ((adV d.QV Y.2).restrict hAV)) = finrank F ↥(fixedSub (d.incl x)) / 2 := by
  have hcW := d.isCompl_fixedSub_W hx
  have hcV := d.isCompl_fixedSub_V hx
  have hY1 : Y.1 ∈ lieCentralizer (gspin d.QW) ((x : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW) := by
    obtain ⟨⟨h1, -⟩, hc⟩ := mem_lieCentralizer.mp hY
    exact mem_lieCentralizer.mpr ⟨h1, congrArg Prod.fst hc⟩
  have hY2 : Y.2 ∈ lieCentralizer (gspin d.QV) ((d.incl x : (CliffordAlgebra d.QV)ˣ) :
      CliffordAlgebra d.QV) := by
    obtain ⟨⟨-, h2⟩, hc⟩ := mem_lieCentralizer.mp hY
    exact mem_lieCentralizer.mpr ⟨h2, congrArg Prod.snd hc⟩
  constructor
  · intro hreg
    obtain ⟨-, -, -, -, hm1, hm2⟩ := d.isRegularNil_diag_factors x hreg
    exact ⟨finrank_soCent_fixed_eq_of_forall_le d.nondeg x hcW hY1 hm1 hA,
      finrank_soCent_fixed_eq_of_forall_le d.nondeg_QV (d.incl x) hcV hY2 hm2 hAV⟩
  · rintro ⟨h1, h2⟩
    have hb1 := finrank_lieCentralizer_fixed_le d.nondeg x hcW hY1 hA
    have hb2 := finrank_lieCentralizer_fixed_le d.nondeg_QV (d.incl x) hcV hY2 hAV
    rw [h1] at hb1
    rw [h2] at hb2
    obtain ⟨O, hO, X, hX, hXe⟩ := exists_nilReg_of_sides d x hx.1
      (movedPartAbelian_of_isGammaElt d x hx) hY1 (hn.map (RingHom.fst _ _)) hb1 hY2
      (hn.map (RingHom.snd _ _)) hb2
    have := d.isRegularNil_of_mem_nilOrbitSet_diag x hO hX
    rwa [hXe] at this

/-! ## `OrbitSpec` is invariant under `G_x(F)` -/

/-- `O_ν` on `U` is preserved by conjugation by `g ∈ GSpin(V)` with `P(g) U = U`. -/
theorem isInOrbitNu_adV_conj {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {Q : QuadraticForm F V} (g : GSpin Q) {U : Submodule F V}
    (hgU : ∀ v ∈ U, specP Q g v ∈ U) (hgU' : ∀ v ∈ U, specP Q g⁻¹ v ∈ U) {ν : F}
    {Z : CliffordAlgebra Q} (hZ : Z ∈ gspin Q) (h : IsInOrbitNu Q U ν (adV Q Z)) :
    IsInOrbitNu Q U ν (adV Q (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * Z *
      (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q))) := by
  have hU : U.map (specPIso g).toIsometry.toLinearMap = U := by
    refine le_antisymm ?_ fun v hv => ⟨specP Q g⁻¹ v, hgU' v hv, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact hgU v hv
    · change specP Q g (specP Q g⁻¹ v) = v
      rw [← specP_mul_apply, mul_inv_cancel, map_one]
      rfl
  have := SingleBlock.isInOrbitNu_map_of (specPIso g).toIsometry
    (specPIso g).toLinearEquiv.injective
    (N₂ := adV Q (((g : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * Z *
      (((g : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)))
    (fun u _ => by
      change specP Q g (adV Q Z u) = adV Q _ (specP Q g u)
      rw [adV_conj g hZ, ← specP_mul_apply, inv_mul_cancel, map_one]
      rfl) h
  rwa [hU] at this

/-- **Luo's recipe is invariant under `G_x(F)`**: `OrbitSpec d x Z → OrbitSpec d x (g Z g⁻¹)` for
`g ∈ G_x(F)` and `Z ∈ 𝔤` (`P(g)` preserves `W'_x` and `V'_x`; `isInOrbitNu_adV_conj`). -/
theorem orbitSpec_conj (x : ↥(GSpin d.QW)) {g : d.ambientˣ}
    (hg : g ∈ grpCentralizer d.G ((d.diag x : d.G) : d.ambientˣ)) {Z : d.ambient}
    (hZ : Z ∈ d.lie) (h : OrbitSpec d x Z) :
    OrbitSpec d x ((g : d.ambient) * Z * (↑g⁻¹ : d.ambient)) := by
  set γ : d.G := ⟨g, hg.1⟩
  have hcomm : g * ((d.diag x : d.G) : d.ambientˣ) = ((d.diag x : d.G) : d.ambientˣ) * g :=
    Subgroup.mem_centralizer_singleton_iff.mp hg.2
  have hc1 : (d.fst γ) * x = x * (d.fst γ) := by
    apply Subtype.ext; apply Units.ext
    exact congrArg (fun u : d.ambientˣ => (u : d.ambient).1) hcomm
  have hc2 : (d.snd γ) * d.incl x = d.incl x * (d.snd γ) := by
    apply Subtype.ext; apply Units.ext
    exact congrArg (fun u : d.ambientˣ => (u : d.ambient).2) hcomm
  have hval : (g : d.ambient) * Z * (↑g⁻¹ : d.ambient) =
      ((((d.fst γ : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Z.1 *
          ((((d.fst γ : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
            CliffordAlgebra d.QW),
        (((d.snd γ : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) * Z.2 *
          ((((d.snd γ : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ)⁻¹ : (CliffordAlgebra d.QV)ˣ) :
            CliffordAlgebra d.QV)) := by
    have := d.pair_conj (d.fst γ) (d.snd γ) Z
    have e : d.pair (d.fst γ, d.snd γ) = γ := by
      apply Subtype.ext; apply Units.ext; rfl
    rw [e] at this
    exact this
  have hUe := prod_top_eq_fixedSub_incl d x
  unfold OrbitSpec at h ⊢
  rw [hval]
  split_ifs at h ⊢ with h1 h2
  · rw [hUe] at h ⊢
    exact isInOrbitNu_adV_conj _ (fun _ hv => specP_mem_fixedSub_of_commute hc2 hv)
      (fun _ hv => specP_mem_fixedSub_of_commute (Commute.inv_left hc2) hv) hZ.2 h
  · exact isInOrbitNu_adV_conj _ (fun _ hv => specP_mem_fixedSub_of_commute hc1 hv)
      (fun _ hv => specP_mem_fixedSub_of_commute (Commute.inv_left hc1) hv) hZ.1 h

/-- The zero orbit contains only `0`. -/
theorem image_val_nilOrbitSet_zero {G : Subgroup d.ambientˣ} {𝔤 : LieSubalgebra F d.ambient} :
    (Subtype.val '' nilOrbitSet (Quotient.mk (nilSetoid G 𝔤)
      ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩) : Set d.ambient) = {0} := by
  ext Z
  constructor
  · rintro ⟨Z, ⟨hn, hZ⟩, rfl⟩
    obtain ⟨g, -, hg⟩ := Quotient.exact hZ
    have : (Z : d.ambient) = (↑g⁻¹ : d.ambient) * ((g : d.ambient) * Z * (↑g⁻¹ : d.ambient)) *
        (g : d.ambient) := by simp [mul_assoc]
    change (g : d.ambient) * Z * (↑g⁻¹ : d.ambient) = 0 at hg
    rw [hg, mul_zero, zero_mul] at this
    exact this
  · rintro rfl
    exact ⟨⟨0, LieSubalgebra.zero_mem _⟩, ⟨IsNilpotent.zero, rfl⟩, rfl⟩

/-! ## The orbit choice along the fixed-space descent -/

section FixDescent

variable {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx
set_option quotPrecheck false in
local notation "μ" => GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg

set_option quotPrecheck false in
/-- The algebra map `C(W'_x) × C(V'_x) → C(W) × C(V)` (componentwise `C(fixIsoW)`,
`C(fixIsoV)`), as a function. -/
local notation "Φ" => fun Z : (d.restrictFix x hx).ambient =>
  (CliffordAlgebra.map (d.fixIsoW x) Z.1, CliffordAlgebra.map (d.fixIsoV hx) Z.2)

theorem fixIsoV_injective : Function.Injective (d.fixIsoV hx) :=
  injective_of_isNondeg _ (d.restrictFix x hx).nondeg_QV

/-- `W'_{μ(y') u} = μ(W'_{y'})` for `u ∈ T_x` with `W'_u = W'_x`. -/
theorem fixedSub_fixMap_mul_eq_map (y' : ↥(GSpin (d.restrictFix x hx).QW)) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x) :
    fixedSub (μ y' * u) = (fixedSub y').map (d.fixIsoW x).toLinearMap := by
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := d.exists_eq_fixIsoW_of_mem_fixedSub_fixMap_mul hx y' hu hfu hv
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact d.fixIsoW_mem_fixedSub_fixMap_mul hx y' hu hw

/-- `V'_{μ(y') u} = μ(V'_{y'})`. -/
theorem prod_top_fixedSub_fixMap_mul_eq_map (y' : ↥(GSpin (d.restrictFix x hx).QW))
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x) :
    (fixedSub (μ y' * u)).prod (⊤ : Submodule F d.Z) =
      ((fixedSub y').prod (⊤ : Submodule F d.Z)).map (d.fixIsoV hx).toLinearMap := by
  rw [d.fixedSub_fixMap_mul_eq_map hx y' hu hfu]
  ext ⟨w, z⟩
  constructor
  · rintro ⟨⟨w', hw', hw⟩, -⟩
    exact ⟨(w', z), ⟨hw', trivial⟩, Prod.ext hw rfl⟩
  · rintro ⟨⟨w', z'⟩, ⟨hw', -⟩, he⟩
    exact ⟨⟨w', hw', congrArg Prod.fst he⟩, trivial⟩

/-- **Luo's recipe is transported by the descent**: for `Y' ∈ 𝔤'`,
`OrbitSpec d (μ(y') u) (Φ Y') ↔ OrbitSpec d' y' Y'` (`isInOrbitNu_map_iff` along `fixIsoW`,
`fixIsoV`; the dimension tests agree since `W'_{μ(y')u} = μ(W'_{y'})`, and `ν` is the same). -/
theorem orbitSpec_fixMap_mul_iff (y' : ↥(GSpin (d.restrictFix x hx).QW)) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x) {Y' : (d').ambient}
    (hY' : Y' ∈ (d').lie) :
    OrbitSpec d (μ y' * u) (Φ Y') ↔ OrbitSpec (d') y' Y' := by
  have hW := d.fixedSub_fixMap_mul_eq_map hx y' hu hfu
  have hV := d.prod_top_fixedSub_fixMap_mul_eq_map hx y' hu hfu
  have fW : finrank F ↥(fixedSub (μ y' * u)) = finrank F ↥(fixedSub y') := by
    rw [hW]; exact (Submodule.equivMapOfInjective _ (d.fixIsoW_injective x) _).finrank_eq.symm
  have fV : finrank F ↥((fixedSub (μ y' * u)).prod (⊤ : Submodule F d.Z)) =
      finrank F ↥((fixedSub y').prod (⊤ : Submodule F (d').Z)) := by
    rw [hV]; exact (Submodule.equivMapOfInjective _ (d.fixIsoV_injective hx) _).finrank_eq.symm
  unfold OrbitSpec
  rw [fW, fV]
  split_ifs
  · rw [hV]
    exact SingleBlock.isInOrbitNu_map_iff (d.fixIsoV hx) (d.fixIsoV_injective hx)
      fun v _ => (adV_map_apply_isometry (d.fixIsoV hx) hY'.2 v).symm
  · rw [hW]
    exact SingleBlock.isInOrbitNu_map_iff (d.fixIsoW x) (d.fixIsoW_injective x)
      fun v _ => (adV_map_apply_isometry (d.fixIsoW x) hY'.1 v).symm
  · exact Iff.rfl

/-- `P(μ(y') u) ∘ fixIsoW = fixIsoW ∘ P(y')`. -/
theorem specP_fixMap_mul_fixIsoW (y' : ↥(GSpin (d.restrictFix x hx).QW)) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) (w : Fin (d.fixDim x) → F) :
    specP d.QW (μ y' * u) (d.fixIsoW x w) = d.fixIsoW x (specP _ y' w) := by
  rw [specP_mul_apply, hu.2 _ (d.fixIsoW_mem x w), specP_map_apply]

/-- `P(incl(μ(y') u)) ∘ fixIsoV = fixIsoV ∘ P(incl' y')`. -/
theorem specP_incl_fixMap_mul_fixIsoV (y' : ↥(GSpin (d.restrictFix x hx).QW))
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x) (v : (d').V) :
    specP d.QV (d.incl (μ y' * u)) (d.fixIsoV hx v) =
      d.fixIsoV hx (specP _ ((d').incl y') v) := by
  have hfix : specP d.QV (d.incl u) (d.fixIsoV hx v) = d.fixIsoV hx v := by
    rw [fixIsoV_apply]
    have := LinearMap.congr_fun (d.specP_incl_eq_prodMap u) (d.fixIsoW x v.1, v.2)
    simp only [LinearEquiv.coe_coe, LinearMap.prodMap_apply, LinearMap.id_apply] at this
    rw [this, hu.2 _ (d.fixIsoW_mem x _)]
  rw [map_mul, specP_mul_apply, hfix, d.incl_map_fixIsoW hx, specP_map_apply]

/-- `u ∈ T_x` commutes with `C(fixIsoW)(Z)` for every `Z`. -/
theorem commute_map_fixIsoW_of_mem_torusOf {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (Z : CliffordAlgebra (d').QW) :
    Commute ((u : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
      (CliffordAlgebra.map (d.fixIsoW x) Z) := by
  refine commute_algHom_of_commute_ι (CliffordAlgebra.map (d.fixIsoW x)) (fun w => ?_) Z
  rw [CliffordAlgebra.map_apply_ι]
  have h1 := mul_ι_eq_ι_specP_mul u (d.fixIsoW x w)
  rw [LinearEquiv.coe_coe, hu.2 _ (d.fixIsoW_mem x w)] at h1
  exact h1

/-- `incl u`, `u ∈ T_x`, commutes with `C(fixIsoV)(Z)` for every `Z`. -/
theorem commute_map_fixIsoV_of_mem_torusOf {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (Z : CliffordAlgebra (d').QV) :
    Commute ((d.incl u : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)
      (CliffordAlgebra.map (d.fixIsoV hx) Z) := by
  refine commute_algHom_of_commute_ι (CliffordAlgebra.map (d.fixIsoV hx)) (fun v => ?_) Z
  rw [CliffordAlgebra.map_apply_ι]
  have h1 := mul_ι_eq_ι_specP_mul (d.incl u) (d.fixIsoV hx v)
  have hfix : (specP d.QV (d.incl u) : d.V →ₗ[F] d.V) (d.fixIsoV hx v) = d.fixIsoV hx v := by
    rw [d.specP_incl_eq_prodMap u]
    simp only [fixIsoV_apply, LinearMap.prodMap_apply, LinearMap.id_apply]
    rw [LinearEquiv.coe_coe, hu.2 _ (d.fixIsoW_mem x _)]
  rw [hfix] at h1
  exact h1

/-- `Φ` maps `𝔤'_{y'}` into `𝔤_{μ(y') u}`. -/
theorem map_mem_lieCentralizer_fixMap_mul (y' : ↥(GSpin (d.restrictFix x hx).QW))
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x) {Y' : (d').ambient}
    (hY' : Y' ∈ lieCentralizer (d').lie ((((d').diag y' : (d').G) : (d').ambientˣ) :
      (d').ambient)) :
    Φ Y' ∈ lieCentralizer d.lie (((d.diag (μ y' * u) : d.G) : d.ambientˣ) : d.ambient) := by
  obtain ⟨⟨h1, h2⟩, hc⟩ := mem_lieCentralizer.mp hY'
  have hc1 : ((y' : (CliffordAlgebra (d').QW)ˣ) : CliffordAlgebra (d').QW) * Y'.1 =
      Y'.1 * ((y' : (CliffordAlgebra (d').QW)ˣ) : CliffordAlgebra (d').QW) := congrArg Prod.fst hc
  have hc2 : (((d').incl y' : (CliffordAlgebra (d').QV)ˣ) : CliffordAlgebra (d').QV) * Y'.2 =
      Y'.2 * (((d').incl y' : (CliffordAlgebra (d').QV)ˣ) : CliffordAlgebra (d').QV) :=
    congrArg Prod.snd hc
  refine mem_lieCentralizer.mpr ⟨⟨map_mem_gspin_of_isNondeg _ (d').nondeg h1,
    map_mem_gspin_of_isNondeg _ (d').nondeg_QV h2⟩, Prod.ext ?_ ?_⟩
  · change (((μ y' * u : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
        CliffordAlgebra.map (d.fixIsoW x) Y'.1 = CliffordAlgebra.map (d.fixIsoW x) Y'.1 *
        (((μ y' * u : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
    have hμ : Commute (((μ y' : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
        (CliffordAlgebra.map (d.fixIsoW x) Y'.1) := by
      rw [GSpin.coe_map]
      show _ * _ = _ * _
      rw [← map_mul, ← map_mul, hc1]
    rw [Subgroup.coe_mul, Units.val_mul]
    exact (hμ.mul_left (d.commute_map_fixIsoW_of_mem_torusOf hx hu Y'.1)).eq
  · change (((d.incl (μ y' * u) : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) *
        CliffordAlgebra.map (d.fixIsoV hx) Y'.2 = CliffordAlgebra.map (d.fixIsoV hx) Y'.2 *
        (((d.incl (μ y' * u) : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)
    have hμ : Commute (((d.incl (μ y') : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) :
        CliffordAlgebra d.QV) (CliffordAlgebra.map (d.fixIsoV hx) Y'.2) := by
      rw [d.incl_map_fixIsoW hx, GSpin.coe_map]
      show _ * _ = _ * _
      rw [← map_mul, ← map_mul, hc2]
    rw [map_mul, Subgroup.coe_mul, Units.val_mul]
    exact (hμ.mul_left (d.commute_map_fixIsoV_of_mem_torusOf hx hu Y'.2)).eq

/-- `Φ` preserves nilpotency. -/
theorem isNilpotent_map_pair {Y' : (d').ambient} (hn : IsNilpotent Y') : IsNilpotent (Φ Y') := by
  obtain ⟨k, hk⟩ := hn
  refine ⟨k, Prod.ext ?_ ?_⟩
  · rw [Prod.pow_fst, ← map_pow, ← Prod.pow_fst, hk]
    simp
  · rw [Prod.pow_snd, ← map_pow, ← Prod.pow_snd, hk]
    simp

/-- A pair of nilpotent elements is nilpotent. -/
theorem isNilpotent_pair {A B : Type*} [Ring A] [Ring B] {a : A} {b : B} (ha : IsNilpotent a)
    (hb : IsNilpotent b) : IsNilpotent (a, b) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨k, hk⟩ := hb
  refine ⟨n + k, ?_⟩
  rw [Prod.pow_mk, pow_eq_zero_of_le (Nat.le_add_right n k) hn,
    pow_eq_zero_of_le (Nat.le_add_left k n) hk]
  rfl

/-- `V'_{μ(y') u} = fixIsoV(V'_{y'})` (as fixed spaces of `incl`). -/
theorem fixedSub_incl_fixMap_mul_eq_map (y' : ↥(GSpin (d.restrictFix x hx).QW))
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x) :
    fixedSub (d.incl (μ y' * u)) = (fixedSub ((d').incl y')).map (d.fixIsoV hx).toLinearMap := by
  rw [← prod_top_eq_fixedSub_incl d, d.prod_top_fixedSub_fixMap_mul_eq_map hx y' hu hfu]
  congr 1
  exact prod_top_eq_fixedSub_incl (d') y'

/-- **Regularity is transported by the descent**: for a nilpotent `Y' ∈ 𝔤'_{y'}`, `y' ∈ Γ'` and
`μ(y') u ∈ Γ`, `Φ Y'` is regular in `𝔤_{μ(y') u}` iff `Y'` is regular in `𝔤'_{y'}`
(`isRegularNil_diag_iff` on both sides; the fixed spaces correspond by `fixIsoW`, `fixIsoV`,
`finrank_soCent_restrict_eq`). -/
theorem isRegularNil_map_iff (y' : ↥(GSpin (d.restrictFix x hx).QW)) (hy' : (d').IsGammaElt y')
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x)
    (hyΓ : d.IsGammaElt (μ y' * u)) {Y' : (d').ambient}
    (hY' : Y' ∈ lieCentralizer (d').lie ((((d').diag y' : (d').G) : (d').ambientˣ) :
      (d').ambient)) (hn : IsNilpotent Y') :
    IsRegularNil (lieCentralizer d.lie (((d.diag (μ y' * u) : d.G) : d.ambientˣ) : d.ambient))
      (Φ Y') ↔
    IsRegularNil (lieCentralizer (d').lie ((((d').diag y' : (d').G) : (d').ambientˣ) :
      (d').ambient)) Y' := by
  have hY := d.map_mem_lieCentralizer_fixMap_mul hx y' hu hY'
  have hnY := d.isNilpotent_map_pair hx hn
  obtain ⟨⟨h1, h2⟩, hc⟩ := mem_lieCentralizer.mp hY'
  have hY'1 : Y'.1 ∈ lieCentralizer (gspin (d').QW)
      ((y' : (CliffordAlgebra (d').QW)ˣ) : CliffordAlgebra (d').QW) :=
    mem_lieCentralizer.mpr ⟨h1, congrArg Prod.fst hc⟩
  have hY'2 : Y'.2 ∈ lieCentralizer (gspin (d').QV)
      (((d').incl y' : (CliffordAlgebra (d').QV)ˣ) : CliffordAlgebra (d').QV) :=
    mem_lieCentralizer.mpr ⟨h2, congrArg Prod.snd hc⟩
  obtain ⟨hA', -⟩ := finrank_lieCentralizer_fixed (d').nondeg y' ((d').isCompl_fixedSub_W hy') hY'1
  obtain ⟨hAV', -⟩ := finrank_lieCentralizer_fixed (d').nondeg_QV ((d').incl y')
    ((d').isCompl_fixedSub_V hy') hY'2
  obtain ⟨⟨k1, k2⟩, kc⟩ := mem_lieCentralizer.mp hY
  have hY1 : (Φ Y').1 ∈ lieCentralizer (gspin d.QW)
      (((μ y' * u : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    mem_lieCentralizer.mpr ⟨k1, congrArg Prod.fst kc⟩
  have hY2 : (Φ Y').2 ∈ lieCentralizer (gspin d.QV)
      ((d.incl (μ y' * u) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) :=
    mem_lieCentralizer.mpr ⟨k2, congrArg Prod.snd kc⟩
  obtain ⟨hA, -⟩ := finrank_lieCentralizer_fixed d.nondeg _ (d.isCompl_fixedSub_W hyΓ) hY1
  obtain ⟨hAV, -⟩ := finrank_lieCentralizer_fixed d.nondeg_QV _ (d.isCompl_fixedSub_V hyΓ) hY2
  have hWeq := d.fixedSub_fixMap_mul_eq_map hx y' hu hfu
  have hVeq := d.fixedSub_incl_fixMap_mul_eq_map hx y' hu hfu
  rw [d.isRegularNil_diag_iff hyΓ hY hnY hA hAV, (d').isRegularNil_diag_iff hy' hY' hn hA' hAV',
    finrank_soCent_restrict_eq (d.fixIsoW x) (d.fixIsoW_injective x) hWeq hA' hA
      (fun a _ => adV_map_apply_isometry _ h1 a),
    finrank_soCent_restrict_eq (d.fixIsoV hx) (d.fixIsoV_injective hx) hVeq hAV' hAV
      (fun a _ => adV_map_apply_isometry _ h2 a)]
  have e1 : finrank F ↥(fixedSub (μ y' * u)) = finrank F ↥(fixedSub y') := by
    rw [hWeq]; exact (Submodule.equivMapOfInjective _ (d.fixIsoW_injective x) _).finrank_eq.symm
  have e2 : finrank F ↥(fixedSub (d.incl (μ y' * u))) = finrank F ↥(fixedSub ((d').incl y')) := by
    rw [hVeq]; exact (Submodule.equivMapOfInjective _ (d.fixIsoV_injective hx) _).finrank_eq.symm
  rw [e1, e2]

/-- **Nilpotent elements of `𝔤_{μ(y') u}` come from `𝔤'_{y'}`**, for `μ(y') u ∈ Γ(G,H)`: they
kill `W''_{μ(y')u}` and `V''_{μ(y')u}` (`adV_fst_eq_zero_of_isNilpotent_diag`,
`adV_snd_eq_zero_of_isNilpotent_diag`), so they lift (`exists_lift_factor`). -/
theorem exists_lift_of_isNilpotent (y' : ↥(GSpin (d.restrictFix x hx).QW)) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) (hfu : fixedSub u = fixedSub x) (hyΓ : d.IsGammaElt (μ y' * u))
    {Y : d.ambient}
    (hY : Y ∈ lieCentralizer d.lie (((d.diag (μ y' * u) : d.G) : d.ambientˣ) : d.ambient))
    (hn : IsNilpotent Y) :
    ∃ Y' : (d').ambient, Y' ∈ lieCentralizer (d').lie ((((d').diag y' : (d').G) :
      (d').ambientˣ) : (d').ambient) ∧ IsNilpotent Y' ∧ Φ Y' = Y := by
  obtain ⟨⟨h1, h2⟩, hc⟩ := mem_lieCentralizer.mp hY
  have hY1 : Y.1 ∈ lieCentralizer (gspin d.QW)
      (((μ y' * u : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    mem_lieCentralizer.mpr ⟨h1, congrArg Prod.fst hc⟩
  have hY2 : Y.2 ∈ lieCentralizer (gspin d.QV)
      ((d.incl (μ y' * u) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) :=
    mem_lieCentralizer.mpr ⟨h2, congrArg Prod.snd hc⟩
  have hn1 := hn.map (RingHom.fst _ _)
  have hn2 := hn.map (RingHom.snd _ _)
  have hWeq := d.fixedSub_fixMap_mul_eq_map hx y' hu hfu
  have hVeq := d.fixedSub_incl_fixMap_mul_eq_map hx y' hu hfu
  obtain ⟨Z1, hZ1, hZ1n, hZ1e⟩ := exists_lift_factor (d.fixIsoW x) (d').nondeg d.nondeg y'
    (μ y' * u) (d.specP_fixMap_mul_fixIsoW hx y' hu) (d.isCompl_fixedSub_W hyΓ)
    (by rw [hWeq]; exact LinearMap.map_le_range) hY1 hn1
    (d.adV_fst_eq_zero_of_isNilpotent_diag hyΓ hY1 hn1)
  obtain ⟨Z2, hZ2, hZ2n, hZ2e⟩ := exists_lift_factor (d.fixIsoV hx) (d').nondeg_QV d.nondeg_QV
    ((d').incl y') (d.incl (μ y' * u)) (d.specP_incl_fixMap_mul_fixIsoV hx y' hu)
    (d.isCompl_fixedSub_V hyΓ) (by rw [hVeq]; exact LinearMap.map_le_range) hY2 hn2
    (d.adV_snd_eq_zero_of_isNilpotent_diag hyΓ hY2 hn2)
  obtain ⟨hZ1g, hZ1c⟩ := mem_lieCentralizer.mp hZ1
  obtain ⟨hZ2g, hZ2c⟩ := mem_lieCentralizer.mp hZ2
  exact ⟨(Z1, Z2), mem_lieCentralizer.mpr ⟨⟨hZ1g, hZ2g⟩, Prod.ext hZ1c hZ2c⟩,
    isNilpotent_pair hZ1n hZ2n, Prod.ext hZ1e hZ2e⟩

/-- `Φ` intertwines conjugation by `g' ∈ G'` and by `fixEmbed g'`. -/
theorem map_conj_fixEmbed (g' : (d').G) (Y' : (d').ambient) :
    Φ (((g' : (d').ambientˣ) : (d').ambient) * Y' *
        (((g' : (d').ambientˣ)⁻¹ : (d').ambientˣ) : (d').ambient)) =
      (((d.fixEmbed hx g' : d.G) : d.ambientˣ) : d.ambient) * Φ Y' *
        ((((d.fixEmbed hx g' : d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) := by
  have hi : ((d.fixEmbed hx g' : d.G) : d.ambientˣ)⁻¹ =
      ((d.fixEmbed hx g'⁻¹ : d.G) : d.ambientˣ) := by
    rw [map_inv, Subgroup.coe_inv]
  have hi' : ((g' : (d').ambientˣ)⁻¹ : (d').ambientˣ) = ((g'⁻¹ : (d').G) : (d').ambientˣ) :=
    (Subgroup.coe_inv _ g').symm
  rw [hi, hi']
  refine Prod.ext ?_ ?_
  · change CliffordAlgebra.map (d.fixIsoW x) (_ * Y'.1 * _) = _
    rw [map_mul, map_mul]
    rfl
  · change CliffordAlgebra.map (d.fixIsoV hx) (_ * Y'.2 * _) = _
    rw [map_mul, map_mul]
    rfl

/-- `fixEmbed` maps `G'_{y'}` into `G_{μ(y') u}` for `u ∈ T_x`. -/
theorem fixEmbed_mem_grpCentralizer (y' : ↥(GSpin (d.restrictFix x hx).QW)) {u : ↥(GSpin d.QW)}
    (hu : u ∈ d.torusOf x) {g' : (d').G}
    (hg' : (g' : (d').ambientˣ) ∈ grpCentralizer (d').G (((d').diag y' : (d').G) :
      (d').ambientˣ)) :
    ((d.fixEmbed hx g' : d.G) : d.ambientˣ) ∈
      grpCentralizer d.G ((d.diag (μ y' * u) : d.G) : d.ambientˣ) := by
  refine ⟨(d.fixEmbed hx g').2, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
  have hc := Subgroup.mem_centralizer_singleton_iff.mp hg'.2
  have hc1 : (((g' : (d').ambientˣ) : (d').ambient)).1 *
      ((y' : (CliffordAlgebra (d').QW)ˣ) : CliffordAlgebra (d').QW) =
      ((y' : (CliffordAlgebra (d').QW)ˣ) : CliffordAlgebra (d').QW) *
        (((g' : (d').ambientˣ) : (d').ambient)).1 :=
    congrArg (fun v : (d').ambientˣ => (v : (d').ambient).1) hc
  have hc2 : (((g' : (d').ambientˣ) : (d').ambient)).2 *
      (((d').incl y' : (CliffordAlgebra (d').QV)ˣ) : CliffordAlgebra (d').QV) =
      (((d').incl y' : (CliffordAlgebra (d').QV)ˣ) : CliffordAlgebra (d').QV) *
        (((g' : (d').ambientˣ) : (d').ambient)).2 :=
    congrArg (fun v : (d').ambientˣ => (v : (d').ambient).2) hc
  refine Units.ext (Prod.ext ?_ ?_)
  · change CliffordAlgebra.map (d.fixIsoW x) (((g' : (d').ambientˣ) : (d').ambient)).1 *
        (((μ y' * u : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
      (((μ y' * u : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
        CliffordAlgebra.map (d.fixIsoW x) (((g' : (d').ambientˣ) : (d').ambient)).1
    have hμ : Commute (((μ y' : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
        (CliffordAlgebra.map (d.fixIsoW x) (((g' : (d').ambientˣ) : (d').ambient)).1) := by
      rw [GSpin.coe_map]
      show _ * _ = _ * _
      rw [← map_mul, ← map_mul, hc1]
    rw [Subgroup.coe_mul, Units.val_mul]
    exact ((hμ.mul_left (d.commute_map_fixIsoW_of_mem_torusOf hx hu _)).eq).symm
  · change CliffordAlgebra.map (d.fixIsoV hx) (((g' : (d').ambientˣ) : (d').ambient)).2 *
        (((d.incl (μ y' * u) : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) =
      (((d.incl (μ y' * u) : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) *
        CliffordAlgebra.map (d.fixIsoV hx) (((g' : (d').ambientˣ) : (d').ambient)).2
    have hμ : Commute (((d.incl (μ y') : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) :
        CliffordAlgebra d.QV)
        (CliffordAlgebra.map (d.fixIsoV hx) (((g' : (d').ambientˣ) : (d').ambient)).2) := by
      rw [d.incl_map_fixIsoW hx, GSpin.coe_map]
      show _ * _ = _ * _
      rw [← map_mul, ← map_mul, hc2]
    rw [map_mul, Subgroup.coe_mul, Units.val_mul]
    exact ((hμ.mul_left (d.commute_map_fixIsoV_of_mem_torusOf hx hu _)).eq).symm

/-- If Luo's recipe is met by a regular nilpotent orbit of `𝔤_{μ(y') u}`, it is met by one of
`𝔤'_{y'}` (lift a representative, `exists_lift_of_isNilpotent`). -/
theorem exists_orbitSpec_of_fixMap_mul (y' : ↥(GSpin (d.restrictFix x hx).QW))
    (hy' : (d').IsGammaElt y') {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x) (hyΓ : d.IsGammaElt (μ y' * u))
    (h : ∃ O ∈ NilReg (grpCentralizer d.G ((d.diag (μ y' * u) : d.G) : d.ambientˣ))
        (lieCentralizer d.lie (((d.diag (μ y' * u) : d.G) : d.ambientˣ) : d.ambient)),
        ∃ X ∈ nilOrbitSet O, OrbitSpec d (μ y' * u) (X : d.ambient)) :
    ∃ O' ∈ NilReg (grpCentralizer (d').G (((d').diag y' : (d').G) : (d').ambientˣ))
      (lieCentralizer (d').lie ((((d').diag y' : (d').G) : (d').ambientˣ) : (d').ambient)),
      ∃ X' ∈ nilOrbitSet O', OrbitSpec (d') y' (X' : (d').ambient) := by
  obtain ⟨O, hO, Z, hZO, hZs⟩ := h
  have hZreg := d.isRegularNil_of_mem_nilOrbitSet_diag _ hO hZO
  obtain ⟨Z', hZ'm, hZ'n, hZ'e⟩ := d.exists_lift_of_isNilpotent hx y' hu hfu hyΓ Z.2 hZO.1
  exact ⟨_, mk_mem_nilReg_of_isRegularNil _ _
      (fun g hg Z hZ => (d').conj_mem_lieCentralizer_diag _ hg hZ) ⟨Z', hZ'm, hZ'n⟩
      ((d.isRegularNil_map_iff hx y' hy' hu hfu hyΓ hZ'm hZ'n).1 (by rw [hZ'e]; exact hZreg)),
    ⟨Z', hZ'm⟩, ⟨hZ'n, rfl⟩,
    (d.orbitSpec_fixMap_mul_iff hx y' hu hfu (mem_lieCentralizer.mp hZ'm).1).1
      (by rw [hZ'e]; exact hZs)⟩

/-- `Φ` carries the orbit `O'` of `X'` into any orbit `O` of `𝔤_{μ(y') u}` that contains
`X = Φ X'`. -/
private theorem map_mem_image_nilOrbitSet (y' : ↥(GSpin (d.restrictFix x hx).QW))
    {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    {O' : NilOrbit (grpCentralizer (d').G (((d').diag y' : (d').G) : (d').ambientˣ))
      (lieCentralizer (d').lie ((((d').diag y' : (d').G) : (d').ambientˣ) : (d').ambient))}
    {O : NilOrbit (grpCentralizer d.G ((d.diag (μ y' * u) : d.G) : d.ambientˣ))
      (lieCentralizer d.lie (((d.diag (μ y' * u) : d.G) : d.ambientˣ) : d.ambient))}
    {X' Z' : ↥(lieCentralizer (d').lie ((((d').diag y' : (d').G) : (d').ambientˣ) :
      (d').ambient))} (hX' : X' ∈ nilOrbitSet O') (hZ' : Z' ∈ nilOrbitSet O')
    {X : ↥(lieCentralizer d.lie (((d.diag (μ y' * u) : d.G) : d.ambientˣ) : d.ambient))}
    (hX : X ∈ nilOrbitSet O) (hXe : Φ (X' : (d').ambient) = X) :
    Φ (Z' : (d').ambient) ∈ Subtype.val '' nilOrbitSet O := by
  obtain rfl : ⟨_, d.map_mem_lieCentralizer_fixMap_mul hx y' hu X'.2⟩ = X := Subtype.ext hXe
  obtain ⟨hX'n, hX'O⟩ := hX'
  obtain ⟨hZ'n, hZ'O⟩ := hZ'
  obtain ⟨hXn, hXO⟩ := hX
  -- `Z' = g' X' g'⁻¹` with `g' ∈ G'_{y'}`, so `Φ Z'` is the conjugate of `Φ X'` by `fixEmbed g'`.
  obtain ⟨g', hg', hg'e⟩ := Quotient.exact (hX'O.trans hZ'O.symm)
  refine ⟨⟨_, d.map_mem_lieCentralizer_fixMap_mul hx y' hu Z'.2⟩,
    ⟨d.isNilpotent_map_pair hx hZ'n, ?_⟩, rfl⟩
  refine (Quotient.sound ?_).symm.trans hXO
  refine ⟨_, d.fixEmbed_mem_grpCentralizer hx y' hu (g' := ⟨g', hg'.1⟩) hg', ?_⟩
  change _ = Φ (Z' : (d').ambient)
  rw [← hg'e]
  exact (d.map_conj_fixEmbed hx ⟨g', hg'.1⟩ _).symm

/-- If a regular nilpotent orbit `O` of `𝔤_{μ(y') u}` has an element that meets Luo's recipe, each
element of `O` is the `Φ`-image of an element of `orbitChoice d' y'`. -/
private theorem exists_mem_orbitChoice_map_eq (y' : ↥(GSpin (d.restrictFix x hx).QW))
    (hy' : (d').IsGammaElt y') {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x) (hyΓ : d.IsGammaElt (μ y' * u)) :
    ∀ O ∈ NilReg (grpCentralizer d.G ((d.diag (μ y' * u) : d.G) : d.ambientˣ))
        (lieCentralizer d.lie (((d.diag (μ y' * u) : d.G) : d.ambientˣ) : d.ambient)),
      ∀ X ∈ nilOrbitSet O, OrbitSpec d (μ y' * u) (X : d.ambient) →
        ∀ Z ∈ nilOrbitSet O,
          ∃ Z' ∈ nilOrbitSet (orbitChoice (d') y'), Φ (Z' : (d').ambient) = Z := by
  intro O hO X hX hXs Z hZ
  -- `Z` is regular nilpotent; lift it to a regular nilpotent `Z'` of `𝔤'_{y'}`.
  have hZreg := d.isRegularNil_of_mem_nilOrbitSet_diag (μ y' * u) hO hZ
  obtain ⟨hXn, hXO⟩ := hX
  obtain ⟨hZn, hZO⟩ := hZ
  obtain ⟨Z', hZ'm, hZ'n, hZ'e⟩ := d.exists_lift_of_isNilpotent hx y' hu hfu hyΓ Z.2 hZn
  have hZ'reg := (d.isRegularNil_map_iff hx y' hy' hu hfu hyΓ hZ'm hZ'n).1
    (by rw [hZ'e]; exact hZreg)
  -- `Z` is conjugate to `X`, so it meets the recipe, and so does `Z'`.
  obtain ⟨g, hg, hge⟩ := Quotient.exact (hXO.trans hZO.symm)
  have hZs : OrbitSpec d (μ y' * u) (Z : d.ambient) := by
    rw [← hge]
    exact d.orbitSpec_conj _ hg (mem_lieCentralizer.mp X.2).1 hXs
  have hZ's := (d.orbitSpec_fixMap_mul_iff hx y' hu hfu (mem_lieCentralizer.mp hZ'm).1).1
    (by rw [hZ'e]; exact hZs)
  -- The orbit of `Z'` is therefore the chosen one.
  have e := (d').orbitChoice_eq_of_orbitSpec hy'
    (mk_mem_nilReg_of_isRegularNil _ _
      (fun g hg Z hZ => (d').conj_mem_lieCentralizer_diag _ hg hZ) ⟨Z', hZ'm, hZ'n⟩ hZ'reg)
    ⟨⟨Z', hZ'm⟩, ⟨hZ'n, rfl⟩, hZ's⟩
  exact ⟨⟨Z', hZ'm⟩, ⟨hZ'n, e.symm⟩, hZ'e⟩

/-- If `X' ∈ 𝔤'_{y'}` is in a regular nilpotent orbit and meets Luo's recipe, then
`orbitChoice d (μ(y') u)` is the regular nilpotent orbit of `X = Φ X'`, and `X` meets the recipe. -/
private theorem map_mem_orbitChoice (y' : ↥(GSpin (d.restrictFix x hx).QW))
    (hy' : (d').IsGammaElt y') {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x) (hyΓ : d.IsGammaElt (μ y' * u)) :
    ∀ O' ∈ NilReg (grpCentralizer (d').G (((d').diag y' : (d').G) : (d').ambientˣ))
        (lieCentralizer (d').lie ((((d').diag y' : (d').G) : (d').ambientˣ) : (d').ambient)),
      ∀ X' ∈ nilOrbitSet O', OrbitSpec (d') y' (X' : (d').ambient) →
        orbitChoice d (μ y' * u) ∈ NilReg _ _ ∧
          ∃ X ∈ nilOrbitSet (orbitChoice d (μ y' * u)), Φ (X' : (d').ambient) = X ∧
            OrbitSpec d (μ y' * u) (X : d.ambient) := by
  intro O' hO' X' hX' hX's
  have hX := d.map_mem_lieCentralizer_fixMap_mul hx y' hu X'.2
  have hXn := d.isNilpotent_map_pair hx hX'.1
  have hXreg := (d.isRegularNil_map_iff hx y' hy' hu hfu hyΓ X'.2 hX'.1).2
    ((d').isRegularNil_of_mem_nilOrbitSet_diag y' hO' hX')
  have hXs := (d.orbitSpec_fixMap_mul_iff hx y' hu hfu (mem_lieCentralizer.mp X'.2).1).2 hX's
  have hO := mk_mem_nilReg_of_isRegularNil _ _
    (fun g hg Z hZ => d.conj_mem_lieCentralizer_diag _ hg hZ)
    ⟨Φ (X' : (d').ambient), hX, hXn⟩ hXreg
  have e := d.orbitChoice_eq_of_orbitSpec hyΓ hO ⟨⟨_, hX⟩, ⟨hXn, rfl⟩, hXs⟩
  exact ⟨e ▸ hO, ⟨_, hX⟩, ⟨hXn, e.symm⟩, rfl, hXs⟩

/-- **Orbit choices correspond along the fixed-space descent** (Luo §7.1 applied to `(G'_x, H'_x)`
and to `(G'_y, H'_y)`, `y = μ(y') u`): for `y' ∈ Γ(G'_x, H'_x)`, `u ∈ T_x` with `W'_u = W'_x`,
and `μ(y') u ∈ Γ(G,H)`, the map `Φ = C(fixIsoW) × C(fixIsoV)` carries the elements of
`orbitChoice d' y'` onto those of `orbitChoice d (μ(y') u)`.

Proof: nilpotent elements of `𝔤_{μ(y')u}` are the `Φ`-images of nilpotent elements of `𝔤'_{y'}`
(`exists_lift_of_isNilpotent`), with the same regularity (`isRegularNil_map_iff`) and the same
recipe (`orbitSpec_fixMap_mul_iff`); `Φ` intertwines `G'_{y'}` with `fixEmbed(G'_{y'}) ⊆ G_y`
(`map_conj_fixEmbed`), and the recipe is `G_y`-invariant (`orbitSpec_conj`).  If an orbit meets
the recipe on one side it does on the other, and both choices are that unique orbit
(`orbitChoice_eq_of_orbitSpec`); otherwise both are the zero orbit. -/
theorem image_orbitChoice_fixMap_mul (y' : ↥(GSpin (d.restrictFix x hx).QW))
    (hy' : (d').IsGammaElt y') {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x) (hyΓ : d.IsGammaElt (μ y' * u)) :
    (Φ) '' (Subtype.val '' nilOrbitSet (orbitChoice (d') y')) =
      Subtype.val '' nilOrbitSet (orbitChoice d (μ y' * u)) := by
  by_cases hex : ∃ O' ∈ NilReg (grpCentralizer (d').G (((d').diag y' : (d').G) : (d').ambientˣ))
      (lieCentralizer (d').lie ((((d').diag y' : (d').G) : (d').ambientˣ) : (d').ambient)),
      ∃ X' ∈ nilOrbitSet O', OrbitSpec (d') y' (X' : (d').ambient)
  · -- An orbit `O'` meets the recipe: both choices are the orbits of `X' ∈ O'` and of `X = Φ X'`.
    obtain ⟨O', hO', X', hX', hX's⟩ := hex
    -- (The two lemmas are applied to `y'` and `u` first; in one step unification is slow.)
    have h₁ := d.map_mem_orbitChoice hx y' hy' hu hfu hyΓ
    have h₂ := d.exists_mem_orbitChoice_map_eq hx y' hy' hu hfu hyΓ
    obtain ⟨hO, X, hX, hXe, hXs⟩ := h₁ O' hO' X' hX' hX's
    have e' := (d').orbitChoice_eq_of_orbitSpec hy' hO' ⟨X', hX', hX's⟩
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨Z', hZ', rfl⟩, rfl⟩
      exact d.map_mem_image_nilOrbitSet hx y' hu hX' (e' ▸ hZ') hX hXe
    · rintro _ ⟨Z, hZ, rfl⟩
      obtain ⟨Z', hZ', hZ'e⟩ := h₂ _ hO X hX hXs Z hZ
      exact ⟨Z', ⟨Z', hZ', rfl⟩, hZ'e⟩
  · -- No orbit meets the recipe on either side: both choices are the zero orbit.
    have hex' := mt (d.exists_orbitSpec_of_fixMap_mul hx y' hy' hu hfu hyΓ) hex
    have h' := (congrArg (fun O => Subtype.val '' nilOrbitSet O)
      ((d').orbitChoice_eq_of_not_exists y' hex)).trans (d').image_val_nilOrbitSet_zero
    have h := (congrArg (fun O => Subtype.val '' nilOrbitSet O)
      (d.orbitChoice_eq_of_not_exists _ hex')).trans d.image_val_nilOrbitSet_zero
    refine (congrArg (Set.image Φ) h').trans (Eq.trans ?_ h.symm)
    rw [Set.image_singleton]
    simp

end FixDescent

end GGPData

end GSpinGGP
