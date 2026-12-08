/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.JHatCentral
import GSpinGGP.Foundations.VanDantzig

/-!
# Orbit measures and `ĵ` from `𝔥 = 𝔷 ⊕ 𝔪` down to `𝔪`

The converse direction of `JHatCentral.lean`.  Let `𝔥 = 𝔷 ⊕ 𝔪` with `𝔷` commuting with `𝔥`, and
let the nilpotent orbits `O' ⊆ 𝔪`, `O ⊆ 𝔥` be the same set.

* `map_comap_inclusion_of_isOrbitMeasure`: an orbit measure of `O` on `𝔥` is carried by `𝔪`, so it
  is the push-forward of its restriction to `𝔪`;
* `isOrbitMeasure_comap_of_commute_in`: that restriction is an orbit measure of `O'` on `𝔪`
  when `𝔷` commutes with `𝔪` (a complement of `𝔪_X` in `𝔪` is a complement of `𝔥_X` in `𝔥`,
  `isCompl_map_inclusion_ker_ad`, with the same chart and the same Kirillov form);
  `isOrbitMeasure_comap_of_central_in` is the case of `𝔷` central in `𝔥`;
* `eventually_conj_eq_orbitMap_of_commute_in`: local surjectivity of the orbit charts passes from
  `𝔥` to `𝔪` in the same situation;
* `exists_isJHat_of_central_in`: a function representing the Fourier transform of the orbit measure
  on `𝔥`, averaged along `𝔷`, represents that of the orbit measure on `𝔪`;
* `exists_isOrbitMeasure_isJHat_of_central_in`: existence of the orbit measure and of `ĵ` on `𝔥`
  gives existence on `𝔪`.
-/

noncomputable section

open MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] {A : Type*} [Ring A] [Algebra F A]

section OrbitMeasure

variable [PAdicField F] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
  {G : Subgroup Aˣ} {𝔥 𝔪 : LieSubalgebra F A} {𝔷 : Submodule F A} {b : LinearMap.BilinForm F A}

/-- The inclusion `𝔪 → 𝔥` pulls the orbit `O ⊆ 𝔥` back to the orbit `O' ⊆ 𝔪` with the same
elements. -/
theorem preimage_inclusion_nilOrbitSet (h : 𝔪 ≤ 𝔥) {O' : NilOrbit G 𝔪} {O : NilOrbit G 𝔥}
    (hOO' : (Subtype.val '' nilOrbitSet O : Set A) = Subtype.val '' nilOrbitSet O') :
    (fun m : ↥𝔪 => (⟨m, h m.2⟩ : ↥𝔥)) ⁻¹' nilOrbitSet O = nilOrbitSet O' := by
  ext m
  change (⟨m, h m.2⟩ : ↥𝔥) ∈ nilOrbitSet O ↔ m ∈ nilOrbitSet O'
  rw [← Subtype.val_injective.mem_set_image, ← Subtype.val_injective.mem_set_image (a := m)]
  exact hOO' ▸ Iff.rfl

/-- **An orbit measure of an orbit lying in `𝔪` is the push-forward of its restriction to `𝔪`**:
it is carried by the orbit, hence by `𝔪`. -/
theorem map_comap_inclusion_of_isOrbitMeasure (ψ : NontrivialAddChar F) (h : 𝔪 ≤ 𝔥)
    {O' : NilOrbit G 𝔪} {O : NilOrbit G 𝔥}
    (hOO' : (Subtype.val '' nilOrbitSet O : Set A) = Subtype.val '' nilOrbitSet O')
    {μ : Measure ↥𝔥} (hμ : IsOrbitMeasure G 𝔥 b ψ O μ) :
    (μ.comap fun m : ↥𝔪 => (⟨m, h m.2⟩ : ↥𝔥)).map (fun m : ↥𝔪 => (⟨m, h m.2⟩ : ↥𝔥)) = μ := by
  have hemb := measurableEmbedding_inclusion (F := F) h
  rw [hemb.map_comap]
  refine Measure.restrict_eq_self_of_ae_mem (measure_mono_null ?_ hμ.1)
  intro Y hY hYO
  apply hY
  have : (Y : A) ∈ (Subtype.val '' nilOrbitSet O' : Set A) := hOO' ▸ ⟨Y, hYO, rfl⟩
  obtain ⟨m, -, hm⟩ := this
  exact ⟨m, Subtype.ext hm⟩

/-- **Complements of centralizers along `𝔥 = 𝔷 + 𝔪`.** If `𝔷` commutes with `X ∈ 𝔪`, a
complement `C'` of `𝔪_X = ker (ad X)` in `𝔪` is, through the inclusion, a complement of
`𝔥_X = ker (ad X)` in `𝔥`: an element of `𝔥` is `z + c + k` with `z ∈ 𝔷`, `c ∈ C'`, `k ∈ 𝔪_X`,
and `z + k ∈ 𝔥_X`. -/
theorem isCompl_map_inclusion_ker_ad (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule) (h : 𝔪 ≤ 𝔥)
    {X' : ↥𝔪} (hcen : ∀ Z ∈ 𝔷, Commute Z (X' : A)) {C' : Submodule F ↥𝔪}
    (hC' : IsCompl C' (LinearMap.ker (LieAlgebra.ad F ↥𝔪 X'))) :
    IsCompl (C'.map (LieSubalgebra.inclusion h).toLinearMap)
      (LinearMap.ker (LieAlgebra.ad F ↥𝔥 (LieSubalgebra.inclusion h X'))) := by
  set ιₗ : ↥𝔪 →ₗ[F] ↥𝔥 := (LieSubalgebra.inclusion h).toLinearMap
  set X : ↥𝔥 := LieSubalgebra.inclusion h X'
  have had : ∀ m : ↥𝔪, ((LieAlgebra.ad F ↥𝔥 X (ιₗ m) : ↥𝔥) : A) =
      ((LieAlgebra.ad F ↥𝔪 X' m : ↥𝔪) : A) := fun m => by
    simp only [LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, Ring.lie_def]; rfl
  set C : Submodule F ↥𝔥 := C'.map ιₗ
  change IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X))
  constructor
  · rw [Submodule.disjoint_def]
    rintro v ⟨c, hc, rfl⟩ hv
    have hk : c ∈ LinearMap.ker (LieAlgebra.ad F ↥𝔪 X') := by
      rw [LinearMap.mem_ker]
      refine Subtype.ext ?_
      rw [← had]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hv)
    rw [(Submodule.disjoint_def.mp hC'.1) c hc hk, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro Y _
    have hY : (Y : A) ∈ 𝔷 ⊔ 𝔪.toSubmodule := by rw [← hsum]; exact Y.2
    obtain ⟨z, hz, m, hm, hzm⟩ := Submodule.mem_sup.mp hY
    obtain ⟨c, hc, k, hk, hck⟩ := Submodule.mem_sup.mp
      (hC'.2.eq_top ▸ Submodule.mem_top : (⟨m, hm⟩ : ↥𝔪) ∈ C' ⊔ LinearMap.ker
        (LieAlgebra.ad F ↥𝔪 X'))
    refine Submodule.mem_sup.mpr ⟨ιₗ c, ⟨c, hc, rfl⟩, Y - ιₗ c, ?_, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker]
    refine Subtype.ext ?_
    have hk0 : (X' : A) * k - k * X' = 0 := by
      have := congrArg Subtype.val (LinearMap.mem_ker.mp hk)
      simpa [LieAlgebra.ad_apply, Ring.lie_def] using this
    have hYe : ((Y - ιₗ c : ↥𝔥) : A) = z + k := by
      have hm' : m = (c : A) + k := congrArg Subtype.val hck.symm
      change (Y : A) - c = z + k
      rw [← hzm, hm']; abel
    have hzX : Commute z (X' : A) := hcen z hz
    simp only [LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, Ring.lie_def,
      ZeroMemClass.coe_zero]
    change (X' : A) * ((Y - ιₗ c : ↥𝔥) : A) - ((Y - ιₗ c : ↥𝔥) : A) * X' = 0
    rw [hYe, mul_add, add_mul, hzX.eq]
    rw [show (X' : A) * z + X' * k - (X' * z + k * X') = X' * k - k * X' by abel, hk0]

/-- **Orbit measures from `𝔥 = 𝔷 + 𝔪` down to `𝔪`, for `𝔷` commuting with `𝔪`.**  Let
`𝔥 = 𝔷 + 𝔪` with `𝔷` commuting with `𝔪`, and let the orbits `O' ⊆ 𝔪`, `O ⊆ 𝔥` be the same set.
If `μ` is an orbit measure of `O` on `𝔥` (`IsOrbitMeasure`), its restriction to `𝔪` is an orbit
measure of `O'` on `𝔪`.  At `X ∈ O'`, a complement `C'` of `𝔪_X` in `𝔪` is a complement of
`𝔥_X ⊇ 𝔷` in `𝔥` (`isCompl_map_inclusion_ker_ad`); the chart `Y ↦ e^Y X e^{-Y}` and the Kirillov
form `b(·, [X, ·])` on `C'` are the same for `𝔪` and for `𝔥`. -/
theorem isOrbitMeasure_comap_of_commute_in (ψ : NontrivialAddChar F)
    (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule) (hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔪, Commute Z a)
    (h : 𝔪 ≤ 𝔥) {O' : NilOrbit G 𝔪} {O : NilOrbit G 𝔥}
    (hOO' : (Subtype.val '' nilOrbitSet O : Set A) = Subtype.val '' nilOrbitSet O')
    {μ : Measure ↥𝔥} (hμ : IsOrbitMeasure G 𝔥 b ψ O μ) :
    IsOrbitMeasure G 𝔪 b ψ O' (μ.comap fun m : ↥𝔪 => (⟨m, h m.2⟩ : ↥𝔥)) := by
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalRing_of_moduleTopology F A
  haveI := isModuleTopology_lieSubalgebra 𝔥
  haveI := isModuleTopology_lieSubalgebra 𝔪
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔥
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔪
  set ι : ↥𝔪 → ↥𝔥 := fun m => ⟨m, h m.2⟩ with hιdef
  have hemb : MeasurableEmbedding ι := measurableEmbedding_inclusion h
  set μ' := μ.comap ι
  have hμeq : μ'.map ι = μ := map_comap_inclusion_of_isOrbitMeasure ψ h hOO' hμ
  have hpre : ∀ T, μ' (ι ⁻¹' T) = μ T := fun T => by rw [← hemb.map_apply, hμeq]
  have hnil := preimage_inclusion_nilOrbitSet h hOO'
  obtain ⟨h1, h2, h3⟩ := hμ
  refine ⟨?_, ?_, ?_⟩
  · rw [← hnil, ← Set.preimage_compl, hpre]
    exact h1
  · intro g hg S hS
    have hS' : MeasurableSet (ι '' S) := hemb.measurableSet_image' hS
    calc μ' (Subtype.val ⁻¹' (conjAd F g ⁻¹' (Subtype.val '' S)))
        = μ' (ι ⁻¹' (Subtype.val ⁻¹' (conjAd F g ⁻¹' (Subtype.val '' (ι '' S))))) := by
          rw [Set.image_image]; rfl
      _ = μ (ι '' S) := by rw [hpre, h2 g hg _ hS']
      _ = μ' S := (hemb.comap_apply μ S).symm
  · intro X' hX' C' hC'
    set X : ↥𝔥 := ι X' with hXdef
    have hX : X ∈ nilOrbitSet O := by rw [← hnil] at hX'; exact hX'
    let ιₗ : ↥𝔪 →ₗ[F] ↥𝔥 :=
      { toFun := ι, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hιinj : Function.Injective ιₗ := fun a c hac => Subtype.ext (congrArg Subtype.val hac :)
    have had : ∀ m : ↥𝔪, ((LieAlgebra.ad F ↥𝔥 X (ιₗ m) : ↥𝔥) : A) =
        ((LieAlgebra.ad F ↥𝔪 X' m : ↥𝔪) : A) := fun m => by
      simp only [LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, Ring.lie_def]; rfl
    set C : Submodule F ↥𝔥 := C'.map ιₗ
    have hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X)) :=
      isCompl_map_inclusion_ker_ad hsum h (fun z hz => hcen z hz _ X'.2) hC'
    -- `ι : C' ≃ C`
    let φ : ↥C' ≃ₗ[F] ↥C := Submodule.equivMapOfInjective ιₗ hιinj C'
    have hφ : ∀ c : ↥C', (((φ c : ↥C) : ↥𝔥) : A) = ((c : ↥𝔪) : A) := fun c => by
      rw [Submodule.coe_equivMapOfInjective_apply]; rfl
    haveI : IsModuleTopology F ↥C := isModuleTopologyOfFiniteDimensional (𝕜 := F)
    haveI : IsModuleTopology F ↥C' := isModuleTopologyOfFiniteDimensional (𝕜 := F)
    haveI : IsTopologicalAddGroup ↥C := IsModuleTopology.isTopologicalAddGroup F ↥C
    haveI : IsTopologicalAddGroup ↥C' := IsModuleTopology.isTopologicalAddGroup F ↥C'
    have hφc : Continuous φ := IsModuleTopology.continuous_of_linearMap φ.toLinearMap
    have hφc' : Continuous φ.symm := IsModuleTopology.continuous_of_linearMap φ.symm.toLinearMap
    have hkir : ∀ u v : ↥C',
        ((kirillovForm 𝔥 b X).compl₁₂ C.subtype C.subtype) (φ u) (φ v) =
          ((kirillovForm 𝔪 b X').compl₁₂ C'.subtype C'.subtype) u v := fun u v => by
      simp only [LinearMap.compl₁₂_apply, Submodule.subtype_apply, kirillovForm,
        LinearMap.compl₂_apply, restrictForm]
      change b (((φ u : ↥C) : ↥𝔥) : A) ((LieAlgebra.ad F ↥𝔥 X (φ v) : ↥𝔥) : A) =
        b ((u : ↥𝔪) : A) ((LieAlgebra.ad F ↥𝔪 X' v : ↥𝔪) : A)
      rw [hφ, show ((φ v : ↥C) : ↥𝔥) = ιₗ v from Submodule.coe_equivMapOfInjective_apply _ _ _ _,
        had]
    have hsd := selfDualMeasure_map φ hφc hφc' hkir ψ
    obtain ⟨U, hU, hUS⟩ := h3 X hX C hC
    refine ⟨U, hU, fun S' hS' hS'U => ?_⟩
    have hSm : MeasurableSet (φ '' S') := by
      rw [LinearEquiv.image_eq_preimage_symm]
      exact hS'.preimage hφc'.measurable
    have hSU : ∀ Y ∈ φ '' S', ((Y : ↥𝔥) : A) ∈ U := by
      rintro _ ⟨c, hc, rfl⟩
      rw [hφ]
      exact hS'U c hc
    have key := hUS (φ '' S') hSm hSU
    have himg : (fun Y : ↥C => orbitMap F (X : A) ((Y : ↥𝔥) : A)) '' (φ '' S') =
        (fun Y : ↥C' => orbitMap F (X' : A) ((Y : ↥𝔪) : A)) '' S' := by
      rw [Set.image_image]
      refine Set.image_congr fun c _ => ?_
      rw [hφ]
    rw [himg] at key
    rw [show Subtype.val ⁻¹' ((fun Y : ↥C' => orbitMap F (X' : A) ((Y : ↥𝔪) : A)) '' S') =
        ι ⁻¹' (Subtype.val ⁻¹' ((fun Y : ↥C' => orbitMap F (X' : A) ((Y : ↥𝔪) : A)) '' S'))
        from rfl, hpre, key, hsd]
    let em := (⟨φ.toEquiv, hφc, hφc'⟩ : ↥C' ≃ₜ ↥C).toMeasurableEquiv
    have hem : (em : ↥C' → ↥C) = φ := rfl
    rw [← hem, em.map_apply, hem]
    congr 1
    exact Set.preimage_image_eq _ φ.injective

/-- **Local surjectivity of the orbit charts passes from `𝔥 = 𝔷 + 𝔪` to `𝔪`** when `𝔷` commutes
with `𝔪`: for `X ∈ 𝔪` and a complement `C'` of `𝔪_X`, the inclusion of `C'` is a complement of
`𝔥_X` (`isCompl_map_inclusion_ker_ad`), and the charts of `𝔪` and `𝔥` at `X` agree on it. -/
theorem eventually_conj_eq_orbitMap_of_commute_in (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule)
    (hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔪, Commute Z a) (h : 𝔪 ≤ 𝔥)
    (hsurj : ∀ X : ↥𝔥, ∀ C : Submodule F ↥𝔥,
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X)) → ∀ U ∈ 𝓝 (0 : A),
      ∀ᶠ k : ↥G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥𝔥) : A) ∈ U ∧
        ((k : Aˣ) : A) * (X : A) * (((k : Aˣ)⁻¹ : Aˣ) : A) = orbitMap F (X : A) ((Y : ↥𝔥) : A))
    (X : ↥𝔪) (C : Submodule F ↥𝔪) (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔪 X)))
    {U : Set A} (hU : U ∈ 𝓝 (0 : A)) :
    ∀ᶠ k : ↥G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥𝔪) : A) ∈ U ∧
      ((k : Aˣ) : A) * (X : A) * (((k : Aˣ)⁻¹ : Aˣ) : A) = orbitMap F (X : A) ((Y : ↥𝔪) : A) := by
  filter_upwards [hsurj _ _ (isCompl_map_inclusion_ker_ad hsum h (fun z hz => hcen z hz _ X.2) hC)
    U hU] with k ⟨Y, hYU, hk⟩
  obtain ⟨c, hc, hcY⟩ := Submodule.mem_map.mp Y.2
  have hval : ((Y : ↥𝔥) : A) = ((c : ↥𝔪) : A) := by rw [← hcY]; rfl
  exact ⟨⟨c, hc⟩, hval ▸ hYU, by rw [← hval]; exact hk⟩

/-- **Orbit measures from `𝔥 = 𝔷 ⊕ 𝔪` down to `𝔪`.**  Let `𝔥 = 𝔷 ⊕ 𝔪` with `𝔷` commuting with
`𝔥`, and let the orbits `O' ⊆ 𝔪`, `O ⊆ 𝔥` be the same set.  If `μ` is an orbit measure of `O` on
`𝔥` (`IsOrbitMeasure`), its restriction to `𝔪` is an orbit measure of `O'` on `𝔪`.  At `X ∈ O'`,
a complement `C'` of `𝔪_X` in `𝔪` is a complement of `𝔥_X = 𝔷 ⊕ 𝔪_X` in `𝔥`; the chart
`Y ↦ e^Y X e^{-Y}` and the Kirillov form `b(·, [X, ·])` on `C'` are the same for `𝔪` and for `𝔥`. -/
theorem isOrbitMeasure_comap_of_central_in (ψ : NontrivialAddChar F)
    (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule) (hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔥, Commute Z a)
    (h : 𝔪 ≤ 𝔥) {O' : NilOrbit G 𝔪} {O : NilOrbit G 𝔥}
    (hOO' : (Subtype.val '' nilOrbitSet O : Set A) = Subtype.val '' nilOrbitSet O')
    {μ : Measure ↥𝔥} (hμ : IsOrbitMeasure G 𝔥 b ψ O μ) :
    IsOrbitMeasure G 𝔪 b ψ O' (μ.comap fun m : ↥𝔪 => (⟨m, h m.2⟩ : ↥𝔥)) :=
  isOrbitMeasure_comap_of_commute_in ψ hsum (fun Z hZ a ha => hcen Z hZ a (h ha)) h hOO' hμ

end OrbitMeasure

/-! ## `ĵ` from `𝔥 = 𝔷 ⊕ 𝔪` down to `𝔪` -/

section JHat

variable [PAdicField F] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
  {G : Subgroup Aˣ} {𝔥 𝔪 : LieSubalgebra F A} {𝔷 : Submodule F A} {b : LinearMap.BilinForm F A}

/-- **`Y₀` regular semisimple in `𝔪` makes `Z + Y₀` regular semisimple in `𝔥 = 𝔷 ⊕ 𝔪`**, for `Z ∈ 𝔷`
semisimple and `𝔷` commuting with `𝔥`: `Z + Y₀` is a sum of commuting semisimple elements, and
`𝔥_{Z + Y₀} = 𝔷 ⊕ 𝔪_{Y₀}` is abelian. (Converse of `isRegularSS_of_central_add_in`.) -/
theorem isRegularSS_central_add_of_isRegularSS_in [PerfectField F]
    (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule) (hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔥, Commute Z a)
    {Z Y₀ : A} (hZ : Z ∈ 𝔷) (hZss : IsSS F Z) (hY₀ : Y₀ ∈ 𝔪) (hreg : IsRegularSS 𝔪 Y₀) :
    IsRegularSS 𝔥 (Z + Y₀) := by
  have hY₀𝔥 : Y₀ ∈ 𝔥 := mem_of_toSubmodule_eq_sup_right hsum hY₀
  refine ⟨isSS_add_of_commute (hcen Z hZ Y₀ hY₀𝔥) hZss hreg.1, ⟨fun x y => ?_⟩⟩
  have hC := lieCentralizer_toSubmodule_of_central_in hsum hcen hZ
    (fun Z' hZ' => hcen Z' hZ' Y₀ hY₀𝔥)
  have hx : (x : A) ∈ 𝔷 ⊔ (lieCentralizer 𝔪 Y₀).toSubmodule := by rw [← hC]; exact x.2
  have hy : (y : A) ∈ 𝔷 ⊔ (lieCentralizer 𝔪 Y₀).toSubmodule := by rw [← hC]; exact y.2
  obtain ⟨z₁, hz₁, m₁, hm₁, hx1⟩ := Submodule.mem_sup.mp hx
  obtain ⟨z₂, hz₂, m₂, hm₂, hy1⟩ := Submodule.mem_sup.mp hy
  have hm : (m₁ : A) * m₂ - m₂ * m₁ = 0 := by
    have := congrArg Subtype.val (hreg.2.trivial ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩)
    simpa [Ring.lie_def] using this
  have hm₁𝔥 : m₁ ∈ 𝔥 := mem_of_toSubmodule_eq_sup_right hsum (mem_lieCentralizer.mp hm₁).1
  have hm₂𝔥 : m₂ ∈ 𝔥 := mem_of_toSubmodule_eq_sup_right hsum (mem_lieCentralizer.mp hm₂).1
  have c1 : Commute z₁ ((y : A)) := hcen z₁ hz₁ _ (mem_lieCentralizer.mp y.2).1
  have c2 : Commute z₂ m₁ := hcen z₂ hz₂ _ hm₁𝔥
  refine Subtype.ext ?_
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero]
  rw [← hx1, add_mul, mul_add, c1.eq]
  rw [← hy1] at c1 ⊢
  rw [mul_add m₁, add_mul z₂ m₂ m₁, c2.eq]
  rw [show (z₂ + m₂) * z₁ + (m₁ * z₂ + m₁ * m₂) - ((z₂ + m₂) * z₁ + (m₁ * z₂ + m₂ * m₁)) =
    m₁ * m₂ - m₂ * m₁ by abel, hm]


/-- **`ĵ` from `𝔥 = 𝔷 ⊕ 𝔪` down to `𝔪`.**  Let `𝔥 = 𝔷 ⊕ 𝔪` with `𝔷` semisimple and commuting
with `𝔥`, `b(𝔷, 𝔪) = 0`, `b` nondegenerate on `𝔥` and on `𝔪`, and let the orbit measure of `O` on
`𝔥` be the push-forward of that of `O'` on `𝔪`.  If `j` represents `f ↦ μ_O(f̂)` on `𝔥`
(`IsJHat`), then some function represents `f ↦ μ_{O'}(f̂)` on `𝔪`.

The witness is the average `j'(Y) = c⁻¹ ∫_𝔷 φ(z) j(z + Y) dz`, `φ = 1_K` for a compact open
neighbourhood `K` of `0` in `𝔷` and `c = vol(K)`, rather than the restriction of `j` to `𝔪`: `j` is
only determined almost everywhere and on the regular set, and `𝔪` is a null set of `𝔥` when
`𝔷 ≠ 0`.  For a test function `f` on `𝔪` put `F(z + Y) = φ(z) f(Y)`.  The self-dual measure of `𝔥`
is `κ (dz × dY)` for some `κ > 0`, so `F̂ = κ c f̂` on `𝔪` (Fubini and `b(𝔷, 𝔪) = 0`) and
`∫_𝔥 F j = κ c ∫_𝔪 f j'`; hence `μ_{O'}(f̂) = ∫_𝔪 f j'`.  `j'` is continuous on the regular set of
`𝔪` since `z + Y` is regular in `𝔥` for `Y` regular in `𝔪`
(`isRegularSS_central_add_of_isRegularSS_in`), and locally integrable by Fubini. -/
theorem exists_isJHat_of_central_in [PerfectField F] (ψ : NontrivialAddChar F)
    (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule) (hdisj : Disjoint 𝔷 𝔪.toSubmodule)
    (hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔥, Commute Z a) (hss : ∀ Z ∈ 𝔷, IsSS F Z)
    (horth : ∀ Z ∈ 𝔷, ∀ Y ∈ 𝔪, b Z Y = 0)
    (hnd𝔥 : (restrictForm 𝔥 b).Nondegenerate) (hnd𝔪 : (restrictForm 𝔪 b).Nondegenerate)
    (h : 𝔪 ≤ 𝔥) {O' : NilOrbit G 𝔪} {O : NilOrbit G 𝔥}
    (hμO : orbitMeasure G 𝔥 b ψ O =
      (orbitMeasure G 𝔪 b ψ O').map fun m : ↥𝔪 => (⟨m, h m.2⟩ : ↥𝔥))
    {j : ↥𝔥 → ℂ} (hj : IsJHat G 𝔥 b ψ O j) :
    ∃ j' : ↥𝔪 → ℂ, IsJHat G 𝔪 b ψ O' j' := by
  -- instances
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalRing_of_moduleTopology F A
  haveI := isModuleTopology_lieSubalgebra 𝔥
  haveI := isModuleTopology_lieSubalgebra 𝔪
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔥
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔪
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔥
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔪
  haveI := submodule_isModuleTopology 𝔷
  haveI := submodule_isTopologicalAddGroup 𝔷
  obtain ⟨_, _, _, _, _⟩ := submodule_topology 𝔷
  letI : MeasurableSpace ↥𝔷 := borel ↥𝔷
  haveI : BorelSpace ↥𝔷 := ⟨rfl⟩
  have hsd𝔥 := isSelfDual_selfDualHaar_of_nondegenerate 𝔥 hnd𝔥 ψ
  have hsd𝔪 := isSelfDual_selfDualHaar_of_nondegenerate 𝔪 hnd𝔪 ψ
  haveI := hsd𝔥.1
  haveI := hsd𝔪.1
  set lam : Measure ↥𝔷 := Measure.addHaar
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_prod_of_isCompl hsum hdisj
  have hΦc : Continuous Φ := IsModuleTopology.continuous_of_linearMap Φ.toLinearMap
  have hΦc' : Continuous Φ.symm := IsModuleTopology.continuous_of_linearMap Φ.symm.toLinearMap
  let eΦ : (↥𝔷 × ↥𝔪) ≃ₜ ↥𝔥 := ⟨Φ.toEquiv, hΦc, hΦc'⟩
  let mΦ := eΦ.toMeasurableEquiv
  have hmΦ : (mΦ : (↥𝔷 × ↥𝔪) → ↥𝔥) = Φ := rfl
  set ν : Measure ↥𝔥 := (lam.prod (selfDualHaar 𝔪 b ψ)).map mΦ
  haveI : (lam.prod (selfDualHaar 𝔪 b ψ)).IsAddHaarMeasure := inferInstance
  haveI : ν.IsAddHaarMeasure :=
    Φ.toAddEquiv.isAddHaarMeasure_map (lam.prod (selfDualHaar 𝔪 b ψ)) hΦc hΦc'
  have hκ := Measure.isAddLeftInvariant_eq_smul (selfDualHaar 𝔥 b ψ) ν
  set κ := Measure.addHaarScalarFactor (selfDualHaar 𝔥 b ψ) ν
  have hκ0 : κ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hκ
    exact (Measure.IsAddHaarMeasure.toIsOpenPosMeasure (μ := (selfDualHaar 𝔥 b ψ))).open_pos
        Set.univ isOpen_univ
      Set.univ_nonempty (by rw [hκ]; rfl)
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ0
  -- the cut-off `φ = 1_K` on `𝔷`, `K` a compact open neighbourhood of `0`
  obtain ⟨K, hKc, hKo, h0K, -⟩ := exists_isCompact_isClopen_between
    (isCompact_singleton (x := (0 : ↥𝔷))) isOpen_univ (Set.subset_univ _)
  set φ : ↥𝔷 → ℂ := K.indicator 1 with hφdef
  have hφlc : IsLocallyConstant φ := by
    rw [hφdef, ← LocallyConstant.coe_charFn ℂ hKo]
    exact (LocallyConstant.charFn ℂ hKo).isLocallyConstant
  have hφc : Continuous φ := hφlc.continuous
  have hKm : MeasurableSet K := hKo.isOpen.measurableSet
  set c : ℝ := lam.real K with hcdef
  have hc0 : (c : ℂ) ≠ 0 := by
    have h1 : 0 < lam K := hKo.isOpen.measure_pos lam ⟨0, h0K rfl⟩
    have h2 : lam K ≠ ⊤ := hKc.measure_lt_top.ne
    exact_mod_cast (ENNReal.toReal_pos h1.ne' h2).ne'
  have hφint : ∫ z, φ z ∂lam = c := by
    rw [hφdef, integral_indicator hKm]
    simp only [Pi.one_apply]
    rw [setIntegral_const]
    simp [hcdef]
  -- `j` on `𝔷 × 𝔪`
  have hJ : LocallyIntegrable (fun p : ↥𝔷 × ↥𝔪 => j (Φ p)) (lam.prod (selfDualHaar 𝔪 b ψ)) := by
    have h1 := hj.2.1
    rw [hκ, locallyIntegrable_nnreal_smul_iff hκ0,
      show ν = (lam.prod (selfDualHaar 𝔪 b ψ)).map eΦ from rfl,
      locallyIntegrable_map_homeomorph] at h1
    exact h1
  -- the average of `j` along `𝔷`
  set j' : ↥𝔪 → ℂ := fun Y => (c : ℂ)⁻¹ * ∫ z, φ z * j (Φ (z, Y)) ∂lam with hj'def
  refine ⟨j', ?_, ?_, fun f hf => ?_⟩
  · -- continuity on the regular set
    have hreg : Set.MapsTo (fun p : ↥𝔪 × ↥𝔷 => Φ (p.2, p.1))
        ({Y : ↥𝔪 | IsRegularSS 𝔪 (Y : A)} ×ˢ Set.univ) {X : ↥𝔥 | IsRegularSS 𝔥 (X : A)} := by
      rintro ⟨Y, z⟩ ⟨hY, -⟩
      show IsRegularSS 𝔥 ((Φ (z, Y) : ↥𝔥) : A)
      rw [hΦ]
      exact isRegularSS_central_add_of_isRegularSS_in hsum hcen z.2 (hss _ z.2) Y.2 hY
    have hcont : ContinuousOn (Function.uncurry fun (Y : ↥𝔪) (z : ↥𝔷) => φ z * j (Φ (z, Y)))
        ({Y : ↥𝔪 | IsRegularSS 𝔪 (Y : A)} ×ˢ Set.univ) :=
      (hφc.comp continuous_snd).continuousOn.mul
        (hj.1.comp (hΦc.comp (continuous_snd.prodMk continuous_fst)).continuousOn hreg)
    refine continuousOn_const.mul ?_
    exact continuousOn_integral_of_compact_support hKc hcont fun Y z _ hz => by simp [hφdef, hz]
  · -- local integrability
    intro Y₀
    obtain ⟨W, hWc, hWo, hYW, -⟩ := exists_isCompact_isClopen_between
      (isCompact_singleton (x := Y₀)) isOpen_univ (Set.subset_univ _)
    have hWm : MeasurableSet W := hWo.isOpen.measurableSet
    have hWlc : IsLocallyConstant (W.indicator (1 : ↥𝔪 → ℂ)) := by
      rw [← LocallyConstant.coe_charFn ℂ hWo]
      exact (LocallyConstant.charFn ℂ hWo).isLocallyConstant
    set χ : ↥𝔷 × ↥𝔪 → ℂ := fun p => φ p.1 * W.indicator 1 p.2 with hχdef
    have hχc : Continuous χ := (hφc.comp continuous_fst).mul (hWlc.continuous.comp continuous_snd)
    have hχs : HasCompactSupport χ := by
      refine HasCompactSupport.intro (hKc.prod hWc) fun p hp => ?_
      simp only [Set.mem_prod, not_and_or] at hp
      rcases hp with hp | hp <;> simp [hχdef, hφdef, hp]
    have hint0 : Integrable (fun p => χ p * j (Φ p)) (lam.prod (selfDualHaar 𝔪 b ψ)) := by
      simpa [smul_eq_mul] using hJ.integrable_smul_left_of_hasCompactSupport hχc hχs
    have hint := hint0.integral_prod_right
    refine ⟨W, hWo.isOpen.mem_nhds (hYW rfl), ?_⟩
    have e : (fun Y => ∫ z, χ (z, Y) * j (Φ (z, Y)) ∂lam) =
        W.indicator (fun Y => (c : ℂ) * j' Y) := by
      funext Y
      by_cases hY : Y ∈ W
      · simp only [hχdef, hY, Set.indicator_of_mem, Pi.one_apply, mul_one, hj'def,
          mul_inv_cancel_left₀ hc0]
      · simp [hχdef, hY]
    rw [e, integrable_indicator_iff hWm] at hint
    refine (hint.const_mul (c : ℂ)⁻¹).congr (Eventually.of_forall fun Y => ?_)
    simp only
    rw [inv_mul_cancel_left₀ hc0]
  · -- the defining identity
    set F' : ↥𝔷 × ↥𝔪 → ℂ := fun p => φ p.1 * f p.2 with hF'def
    have hF'c : Continuous F' := (hφc.comp continuous_fst).mul (hf.1.continuous.comp continuous_snd)
    have hF's : HasCompactSupport F' := by
      refine HasCompactSupport.intro (hKc.prod hf.2.isCompact) fun p hp => ?_
      simp only [Set.mem_prod, not_and_or] at hp
      rcases hp with hp | hp
      · simp [hF'def, hφdef, hp]
      · simp [hF'def, image_eq_zero_of_notMem_tsupport hp]
    have hF'lc : IsLocallyConstant F' :=
      (hφlc.comp_continuous continuous_fst).comp₂ (hf.1.comp_continuous continuous_snd) (· * ·)
    set Fh : ↥𝔥 → ℂ := fun X => F' (Φ.symm X) with hFhdef
    have hFh : IsTestFn Fh := ⟨hF'lc.comp_continuous hΦc', hF's.comp_homeomorph eΦ.symm⟩
    have key := hj.2.2 Fh hFh
    have hfour : ∀ Y' : ↥𝔪, fourierLie 𝔥 b ψ Fh ⟨Y', h Y'.2⟩ =
        (κ : ℂ) * ((c : ℂ) * fourierLie 𝔪 b ψ f Y') := by
      intro Y'
      unfold fourierLie fourierWRT
      change ∫ W, Fh W * ψ (restrictForm 𝔥 b W ⟨Y', h Y'.2⟩) ∂(selfDualHaar 𝔥 b ψ) = _
      rw [hκ, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
        integral_map_equiv mΦ]
      congr 1
      have e : ∀ x : ↥𝔷 × ↥𝔪, Fh (mΦ x) * ψ (restrictForm 𝔥 b (mΦ x) ⟨Y', h Y'.2⟩) =
          φ x.1 * (f x.2 * ψ (restrictForm 𝔪 b x.2 Y')) := fun x => by
        show F' (Φ.symm (Φ x)) * ψ (b ((Φ x : ↥𝔥) : A) (Y' : A)) =
          φ x.1 * (f x.2 * ψ (b (x.2 : A) (Y' : A)))
        rw [Φ.symm_apply_apply, hΦ, map_add, LinearMap.add_apply, horth _ x.1.2 _ Y'.2, zero_add,
          hF'def]
        ring
      rw [integral_congr_ae (Eventually.of_forall e),
        integral_prod_mul (L := ℂ) φ (fun y => f y * ψ (restrictForm 𝔪 b y Y')), hφint]
    have hRHS : ∫ X, Fh X * j X ∂(selfDualHaar 𝔥 b ψ) =
        (κ : ℂ) * ((c : ℂ) * ∫ Y, f Y * j' Y ∂(selfDualHaar 𝔪 b ψ)) := by
      rw [hκ, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
        integral_map_equiv mΦ]
      congr 1
      have hint : Integrable (fun p : ↥𝔷 × ↥𝔪 => F' p * j (Φ p))
          (lam.prod (selfDualHaar 𝔪 b ψ)) := by
        simpa [smul_eq_mul] using hJ.integrable_smul_left_of_hasCompactSupport hF'c hF's
      rw [show (fun x => Fh (mΦ x) * j (mΦ x)) = fun p => F' p * j (Φ p) from
        funext fun x => by simp [hFhdef, hmΦ]]
      rw [integral_prod_symm _ hint, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      show ∫ z, F' (z, w) * j (Φ (z, w)) ∂lam =
        (c : ℂ) * (f w * ((c : ℂ)⁻¹ * ∫ z, φ z * j (Φ (z, w)) ∂lam))
      rw [show (c : ℂ) * (f w * ((c : ℂ)⁻¹ * ∫ z, φ z * j (Φ (z, w)) ∂lam)) =
          f w * ∫ z, φ z * j (Φ (z, w)) ∂lam by field_simp, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hF'def]
      ring
    rw [hμO, (measurableEmbedding_inclusion (F := F) h).integral_map] at key
    simp_rw [hfour] at key
    rw [integral_const_mul, integral_const_mul, hRHS] at key
    exact mul_left_cancel₀ hc0 (mul_left_cancel₀ hκc key)

/-- **Existence of the orbit measure and of `ĵ` passes from `𝔥 = 𝔷 ⊕ 𝔪` down to `𝔪`**, under the
hypotheses of `jHat_eq_of_central_in` (without the openness of the regular set).  The restriction
of an orbit measure on `𝔥` is one on `𝔪` (`isOrbitMeasure_comap_of_central_in`); the chosen orbit
measure on `𝔪` pushes forward to the chosen one on `𝔥` (`isOrbitMeasure_map_of_central_in` and
uniqueness on `𝔥`); then `exists_isJHat_of_central_in`.  With `jHat_eq_of_central_in` this gives
`ĵ_𝔥(O, z + Y₀) = ĵ_𝔪(O', Y₀)` for every pair of orbits with the same elements. -/
theorem exists_isOrbitMeasure_isJHat_of_central_in [PerfectField F] (ψ : NontrivialAddChar F)
    (hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule) (hdisj : Disjoint 𝔷 𝔪.toSubmodule)
    (hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔥, Commute Z a) (hss : ∀ Z ∈ 𝔷, IsSS F Z)
    (horth : ∀ Z ∈ 𝔷, ∀ Y ∈ 𝔪, b Z Y = 0)
    (hnd𝔥 : (restrictForm 𝔥 b).Nondegenerate) (hnd𝔪 : (restrictForm 𝔪 b).Nondegenerate)
    (hG𝔪 : ∀ g ∈ G, ∀ Y ∈ 𝔪, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔪)
    (huniq : ∀ (O : NilOrbit G 𝔥) (μ ν : Measure ↥𝔥), IsOrbitMeasure G 𝔥 b ψ O μ →
      IsOrbitMeasure G 𝔥 b ψ O ν → μ = ν)
    {O' : NilOrbit G 𝔪} {O : NilOrbit G 𝔥}
    (hOO' : (Subtype.val '' nilOrbitSet O : Set A) = Subtype.val '' nilOrbitSet O')
    (hμ : ∃ μ, IsOrbitMeasure G 𝔥 b ψ O μ) (hj : ∃ j, IsJHat G 𝔥 b ψ O j) :
    (∃ μ, IsOrbitMeasure G 𝔪 b ψ O' μ) ∧ ∃ j, IsJHat G 𝔪 b ψ O' j := by
  have h : 𝔪 ≤ 𝔥 := fun m hm => mem_of_toSubmodule_eq_sup_right hsum hm
  obtain ⟨μ, hμ⟩ := hμ
  have hμ' : ∃ μ', IsOrbitMeasure G 𝔪 b ψ O' μ' :=
    ⟨_, isOrbitMeasure_comap_of_central_in ψ hsum hcen h hOO' hμ⟩
  refine ⟨hμ', ?_⟩
  have hspec : IsOrbitMeasure G 𝔪 b ψ O' (orbitMeasure G 𝔪 b ψ O') := by
    unfold orbitMeasure; rw [dite_eq_left hμ']; exact hμ'.choose_spec
  have hmap := isOrbitMeasure_map_of_central_in ψ hsum hdisj hcen horth hG𝔪 h hOO' hspec
  have hex : ∃ μ, IsOrbitMeasure G 𝔥 b ψ O μ := ⟨_, hmap⟩
  have hμO : orbitMeasure G 𝔥 b ψ O =
      (orbitMeasure G 𝔪 b ψ O').map fun m : ↥𝔪 => (⟨m, h m.2⟩ : ↥𝔥) := by
    refine huniq O _ _ ?_ hmap
    unfold orbitMeasure; rw [dite_eq_left hex]; exact hex.choose_spec
  obtain ⟨j, hj⟩ := hj
  exact exists_isJHat_of_central_in ψ hsum hdisj hcen hss horth hnd𝔥 hnd𝔪 h hμO hj

end JHat

end GSpinGGP
