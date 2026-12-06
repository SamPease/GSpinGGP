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
* `isOrbitMeasure_comap_of_central_in`: that restriction is an orbit measure of `O'` on `𝔪` (a
  complement of `𝔪_X` in `𝔪` is a complement of `𝔥_X = 𝔷 ⊕ 𝔪_X` in `𝔥`, with the same chart and
  the same Kirillov form).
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
    have hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X)) := by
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
        have hzX : Commute z (X' : A) := hcen z hz _ X.2
        simp only [LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, Ring.lie_def,
          ZeroMemClass.coe_zero]
        change (X' : A) * ((Y - ιₗ c : ↥𝔥) : A) - ((Y - ιₗ c : ↥𝔥) : A) * X' = 0
        rw [hYe, mul_add, add_mul, hzX.eq]
        rw [show (X' : A) * z + X' * k - (X' * z + k * X') = X' * k - k * X' by abel, hk0]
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

end JHat

end GSpinGGP
