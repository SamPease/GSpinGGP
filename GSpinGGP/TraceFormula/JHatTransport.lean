/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CentralizerIso
import GSpinGGP.Foundations.ExpLocal
import GSpinGGP.Foundations.ModuleTopologyPAdic
import GSpinGGP.TraceFormula.JHatSelfDual

/-!
# Transport of `ĵ(O, ·)` along an isomorphism of descent data

`ĵ(O, ·)` (`jHat`) is defined through two choices: the self-dual Haar measure (`selfDualMeasure`)
and the orbit measure (`orbitMeasure`). Along a `CentralizerIso` `ι : (G_x, 𝔤_x) ≃ (G'_y, 𝔤'_y)`:

* `isSelfDual_map_iff`, `isJHat_comp_iff`: the defining conditions are transported (change of
  variables; choice-free);
* `isSelfDual_unique`: a self-dual measure is unique (Weil);
* `selfDualMeasure_map`, `selfDualHaar_map`: hence the chosen self-dual measures correspond;
* `isOrbitMeasure_map_iff`: the defining conditions of orbit measures are transported (uses
  `selfDualMeasure_map` for the Kirillov forms on complements of centralizers);
* `orbitMeasure_map`: hence the chosen orbit measures correspond (given uniqueness);
* `jHat_map`: `ĵ(ι O, ι X) = ĵ(O, X)` for regular `X`, when `b'` is nondegenerate on `𝔤'_y`, the
  regular set of `𝔤'_y` is open, and orbit measures on `𝔤'_y` are unique;
* `jHat_map_of_eq`, `jHat_map_of_eq_left`: the same for data equal to `(G_x, 𝔤_x)`, `(G'_y, 𝔤'_y)`
  (as for `x = 1`, `y = 1`), with the last two conditions on `𝔤'_y` or on `𝔤_x`.

For equal pairs `(G, 𝔤) = (G', 𝔤')`, `nilOrbitCongr` is the identification `Nil(𝔤) ≃ Nil(𝔤')`,
compatible with `ĵ`, `Nil_reg` and the orbits as sets.
-/

noncomputable section

open MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] [PAdicField F]

/-! ## Equal descent data -/

section Congr

variable {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A]
  [IsModuleTopology F A] {G G' : Subgroup Aˣ} {𝔤 𝔤' : LieSubalgebra F A}

/-- The chosen representative of a nilpotent orbit lies in it. -/
theorem out_mem_nilOrbitSet (O : NilOrbit G 𝔤) :
    (⟨(Quotient.out O).val, (Quotient.out O).property.1⟩ : ↥𝔤) ∈ nilOrbitSet O :=
  ⟨(Quotient.out O).property.2, Quotient.out_eq O⟩

/-- For `G = G'` and `𝔤 = 𝔤'`, the identification `Nil(𝔤) ≃ Nil(𝔤')`. -/
def nilOrbitCongr (hG : G = G') (h𝔤 : 𝔤 = 𝔤') : NilOrbit G 𝔤 ≃ NilOrbit G' 𝔤' := by
  subst hG h𝔤
  exact Equiv.refl _

theorem jHat_nilOrbitCongr (hG : G = G') (h𝔤 : 𝔤 = 𝔤') (b : LinearMap.BilinForm F A)
    (ψ : NontrivialAddChar F) (O : NilOrbit G 𝔤) (X : A) :
    jHat G' 𝔤' b ψ (nilOrbitCongr hG h𝔤 O) X = jHat G 𝔤 b ψ O X := by
  subst hG h𝔤
  rfl

theorem nilOrbitCongr_mem_nilReg_iff (hG : G = G') (h𝔤 : 𝔤 = 𝔤') (O : NilOrbit G 𝔤) :
    nilOrbitCongr hG h𝔤 O ∈ NilReg G' 𝔤' ↔ O ∈ NilReg G 𝔤 := by
  subst hG h𝔤
  rfl

theorem exists_mem_nilOrbitSet_nilOrbitCongr_iff (hG : G = G') (h𝔤 : 𝔤 = 𝔤')
    (O : NilOrbit G 𝔤) (P : A → Prop) :
    (∃ Y ∈ nilOrbitSet (nilOrbitCongr hG h𝔤 O), P (Y : A)) ↔ ∃ Y ∈ nilOrbitSet O, P (Y : A) := by
  subst hG h𝔤
  rfl

theorem nilOrbitCongr_mk (hG : G = G') (h𝔤 : 𝔤 = 𝔤') (Y : {X : A // X ∈ 𝔤 ∧ IsNilpotent X}) :
    nilOrbitCongr hG h𝔤 (Quotient.mk _ Y) =
      Quotient.mk (nilSetoid G' 𝔤') ⟨Y.1, h𝔤 ▸ Y.2.1, Y.2.2⟩ := by
  subst hG h𝔤
  rfl

end Congr

variable {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A]
  [IsModuleTopology F A]
  {A' : Type*} [Ring A'] [Algebra F A'] [TopologicalSpace A'] [Module.Finite F A']
  [IsModuleTopology F A']

namespace CentralizerIso

variable {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} {b : LinearMap.BilinForm F A}
  {G' : Subgroup A'ˣ} {𝔤' : LieSubalgebra F A'} {b' : LinearMap.BilinForm F A'}
  {x : Aˣ} {y : A'ˣ} (ι : CentralizerIso G 𝔤 b G' 𝔤' b' x y)

theorem continuous_linEquiv : Continuous ι.linEquiv := by
  haveI := isModuleTopology_lieSubalgebra (lieCentralizer 𝔤 (x : A))
  haveI := isModuleTopology_lieSubalgebra (lieCentralizer 𝔤' (y : A'))
  haveI : ContinuousAdd ↥(lieCentralizer 𝔤 (x : A)) := IsModuleTopology.toContinuousAdd F _
  haveI : ContinuousAdd ↥(lieCentralizer 𝔤' (y : A')) := IsModuleTopology.toContinuousAdd F _
  exact IsModuleTopology.continuous_of_linearMap ι.linEquiv.toLinearMap

theorem continuous_linEquiv_symm : Continuous ι.linEquiv.symm := by
  haveI := isModuleTopology_lieSubalgebra (lieCentralizer 𝔤 (x : A))
  haveI := isModuleTopology_lieSubalgebra (lieCentralizer 𝔤' (y : A'))
  haveI : ContinuousAdd ↥(lieCentralizer 𝔤 (x : A)) := IsModuleTopology.toContinuousAdd F _
  haveI : ContinuousAdd ↥(lieCentralizer 𝔤' (y : A')) := IsModuleTopology.toContinuousAdd F _
  exact IsModuleTopology.continuous_of_linearMap ι.linEquiv.symm.toLinearMap

theorem restrictForm_linEquiv (X Y : ↥(lieCentralizer 𝔤 (x : A))) :
    restrictForm (lieCentralizer 𝔤' (y : A')) b' (ι.linEquiv X) (ι.linEquiv Y) =
      restrictForm (lieCentralizer 𝔤 (x : A)) b X Y :=
  ι.map_bilin X X.2 Y Y.2

/-- **The self-dual Haar measures correspond**: `selfDualHaar 𝔤'_y = ι_* selfDualHaar 𝔤_x`
(`selfDualMeasure_map`). -/
theorem selfDualHaar_map (ψ : NontrivialAddChar F) :
    selfDualHaar (lieCentralizer 𝔤' (y : A')) b' ψ =
      (selfDualHaar (lieCentralizer 𝔤 (x : A)) b ψ).map ι.linEquiv := by
  haveI := isModuleTopology_lieSubalgebra (lieCentralizer 𝔤 (x : A))
  haveI := isModuleTopology_lieSubalgebra (lieCentralizer 𝔤' (y : A'))
  haveI := isTopologicalAddGroup_lieSubalgebra (lieCentralizer 𝔤 (x : A))
  haveI := isTopologicalAddGroup_lieSubalgebra (lieCentralizer 𝔤' (y : A'))
  exact selfDualMeasure_map ι.linEquiv ι.continuous_linEquiv ι.continuous_linEquiv_symm
    ι.restrictForm_linEquiv ψ

variable (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤)

/-- **Orbit measures are transported**: `ι_* μ` satisfies the defining conditions of the orbit
measure of `ι O` iff `μ` satisfies those of `O`. `ι` carries the orbit `O` onto `ι O`
(`linEquiv_mem_nilOrbitSet_iff`), the adjoint action of `G_x(F)` to that of `G'_y(F)`
(`preimage_conjAd_image`), the Kirillov forms `b(·, [X, ·])` to `b'(·, [ι X, ·])`
(`kirillovForm_linEquiv`), complements of `𝔤_{x,X}` to complements of `𝔤'_{y, ι X}`
(`ker_ad_linEquiv`), and the charts `Y ↦ e^Y X e^{-Y}` to the charts at `ι X`
(`preimage_orbitMap_image`; near `0` the chart stays in `𝔤_x`, `exists_nhds_expA_conj_mem`).
The self-dual measures on the complements correspond (`selfDualMeasure_map`, which rests on the
uniqueness `isSelfDual_unique`); neighbourhoods of `0` correspond since `ι` is a linear
homeomorphism of `𝔤_x(F)` onto `𝔤'_y(F)`. -/
theorem isOrbitMeasure_map_iff (ψ : NontrivialAddChar F)
    (O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)))
    (μ : Measure ↥(lieCentralizer 𝔤 (x : A))) :
    IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ
        (ι.nilOrbitEquiv hG O) (μ.map ι.linEquiv) ↔
      IsOrbitMeasure (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O μ := by
  -- instances on `𝔤_x`, `𝔤'_y` and their subspaces
  haveI := t2Space_of_moduleTopology F A
  haveI := t2Space_of_moduleTopology F A'
  haveI := isModuleTopology_lieSubalgebra (lieCentralizer 𝔤 (x : A))
  haveI := isModuleTopology_lieSubalgebra (lieCentralizer 𝔤' (y : A'))
  haveI := isTopologicalAddGroup_lieSubalgebra (lieCentralizer 𝔤 (x : A))
  haveI := isTopologicalAddGroup_lieSubalgebra (lieCentralizer 𝔤' (y : A'))
  let em := ι.linEquiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hem : (em : ↥(lieCentralizer 𝔤 (x : A)) → ↥(lieCentralizer 𝔤' (y : A'))) = ι.linEquiv :=
    rfl
  have hmap : ∀ T, (μ.map ι.linEquiv) T = μ (ι.linEquiv ⁻¹' T) := fun T => by
    rw [← hem]; exact em.map_apply T
  have hnil : ι.linEquiv ⁻¹' nilOrbitSet (ι.nilOrbitEquiv hG O) = nilOrbitSet O :=
    Set.ext fun X => ι.linEquiv_mem_nilOrbitSet_iff hG O X
  -- near `0`, the chart `Y ↦ e^Y X e^{-Y}` stays in `𝔤_x`
  obtain ⟨U₀, hU₀, hconj⟩ := exists_nhds_expA_conj_mem F (A := A)
  have hstay : ∀ X Y : ↥(lieCentralizer 𝔤 (x : A)), (Y : A) ∈ U₀ →
      orbitMap F (X : A) (Y : A) ∈ lieCentralizer 𝔤 (x : A) := fun X Y hY =>
    hconj _ hY (lieCentralizer 𝔤 (x : A)).toSubmodule (fun r hr => by
      have := (lieCentralizer 𝔤 (x : A)).lie_mem Y.2 hr
      rwa [Ring.lie_def] at this) _ X.2
  -- `ι` restricted to a subspace `C` of `𝔤_x` is a linear homeomorphism onto `ι C`
  have hcont : ∀ C : Submodule F ↥(lieCentralizer 𝔤 (x : A)),
      Measurable (ι.linEquiv.submoduleMap C) ∧ Measurable (ι.linEquiv.submoduleMap C).symm :=
    fun C => ⟨(ι.linEquiv.submoduleMap C).toContinuousLinearEquiv.continuous.measurable,
      (ι.linEquiv.submoduleMap C).toContinuousLinearEquiv.symm.continuous.measurable⟩
  -- the self-dual measures for the Kirillov forms on `C` and `ι C` correspond
  have hsd : ∀ (X : ↥(lieCentralizer 𝔤 (x : A))) (C : Submodule F ↥(lieCentralizer 𝔤 (x : A)))
      (T : Set ↥(C.map (ι.linEquiv :
        ↥(lieCentralizer 𝔤 (x : A)) →ₗ[F] ↥(lieCentralizer 𝔤' (y : A'))))),
      selfDualMeasure ((kirillovForm (lieCentralizer 𝔤' (y : A')) b' (ι.linEquiv X)).compl₁₂
          (C.map (ι.linEquiv : ↥(lieCentralizer 𝔤 (x : A)) →ₗ[F] ↥(lieCentralizer 𝔤' (y : A')))).subtype
          (C.map (ι.linEquiv :
            ↥(lieCentralizer 𝔤 (x : A)) →ₗ[F] ↥(lieCentralizer 𝔤' (y : A')))).subtype) ψ T =
        selfDualMeasure ((kirillovForm (lieCentralizer 𝔤 (x : A)) b X).compl₁₂ C.subtype
          C.subtype) ψ (ι.linEquiv.submoduleMap C ⁻¹' T) := by
    intro X C T
    haveI : IsModuleTopology F ↥(C.map (ι.linEquiv :
        ↥(lieCentralizer 𝔤 (x : A)) →ₗ[F] ↥(lieCentralizer 𝔤' (y : A')))) :=
      isModuleTopologyOfFiniteDimensional (𝕜 := F)
    set eC := (ι.linEquiv.submoduleMap C).toContinuousLinearEquiv
    rw [selfDualMeasure_map eC.toLinearEquiv eC.continuous eC.symm.continuous
      (B := (kirillovForm (lieCentralizer 𝔤 (x : A)) b X).compl₁₂ C.subtype C.subtype) (fun u v => by
        simp only [LinearMap.compl₁₂_apply, Submodule.subtype_apply, eC]
        exact ι.kirillovForm_linEquiv X u v) ψ]
    exact eC.toHomeomorph.toMeasurableEquiv.map_apply T
  unfold IsOrbitMeasure
  rw [hmap, Set.preimage_compl, hnil]
  refine and_congr Iff.rfl (and_congr ⟨fun h2' => ?_, fun h2 => ?_⟩ ⟨fun h3' => ?_, fun h3 => ?_⟩)
  · intro g hg S hS
    have hS' : MeasurableSet (ι.linEquiv.symm ⁻¹' S) := hS.preimage em.symm.measurable
    have hpre : ι.linEquiv ⁻¹' (ι.linEquiv.symm ⁻¹' S) = S := by ext; simp
    have := h2' (ι.grp g) (ι.grp_mapsTo hg) _ hS'
    rwa [hmap, hmap, ι.preimage_conjAd_image hG hg, hpre] at this
  · intro g' hg' S' hS'
    obtain ⟨g, hg, rfl⟩ := ι.grp_surjOn hg'
    rw [hmap, hmap, ι.preimage_conjAd_image hG hg]
    exact h2 g hg _ (hS'.preimage em.measurable)
  · intro X hX C hCX
    have hC' := Submodule.isCompl_map ι.linEquiv hCX
    rw [← ι.ker_ad_linEquiv] at hC'
    obtain ⟨U', hU', hUS'⟩ :=
      h3' (ι.linEquiv X) ((ι.linEquiv_mem_nilOrbitSet_iff hG O X).mpr hX) _ hC'
    haveI := IsModuleTopology.toContinuousAdd F A'
    have hlin : Continuous ι.lin := IsModuleTopology.continuous_of_linearMap ι.lin
    refine ⟨(U₀ ∩ ι.orbitNhd) ∩ ι.lin ⁻¹' U', Filter.inter_mem
      (Filter.inter_mem hU₀ ι.orbitNhd_mem_nhds)
      (hlin.continuousAt.preimage_mem_nhds (by rwa [map_zero])), fun S hS hSU => ?_⟩
    have hSm : MeasurableSet (ι.linEquiv.submoduleMap C '' S) := by
      rw [LinearEquiv.image_eq_preimage_symm]
      exact hS.preimage (hcont C).2
    have := hUS' (ι.linEquiv.submoduleMap C '' S) hSm (by
      rintro _ ⟨Y, hY, rfl⟩
      simpa using (hSU Y hY).2)
    rwa [hmap, ι.preimage_orbitMap_image X C S (fun Y hY => hstay X Y (hSU Y hY).1.1)
      (fun Y hY => (hSU Y hY).1.2), hsd,
      Set.preimage_image_eq _ (ι.linEquiv.submoduleMap C).injective] at this
  · intro X' hX' C' hC'
    obtain ⟨X, rfl⟩ := ι.linEquiv.surjective X'
    obtain ⟨C, rfl⟩ : ∃ C : Submodule F ↥(lieCentralizer 𝔤 (x : A)),
        C.map (ι.linEquiv :
          ↥(lieCentralizer 𝔤 (x : A)) →ₗ[F] ↥(lieCentralizer 𝔤' (y : A'))) = C' :=
      ⟨_, Submodule.map_comap_eq_of_surjective ι.linEquiv.surjective C'⟩
    rw [ι.ker_ad_linEquiv] at hC'
    have hX : X ∈ nilOrbitSet O := (ι.linEquiv_mem_nilOrbitSet_iff hG O X).mp hX'
    obtain ⟨U, hU, hUS⟩ :=
      h3 X hX C ((Submodule.orderIsoMapComap ι.linEquiv).isCompl_iff.mpr hC')
    obtain ⟨U', hU', hUU'⟩ := ι.exists_nhds_of_mem_nhds
      (Filter.inter_mem hU (Filter.inter_mem hU₀ ι.orbitNhd_mem_nhds))
    refine ⟨U', hU', fun S' hS' hS'U => ?_⟩
    obtain ⟨S, rfl⟩ : ∃ S, ι.linEquiv.submoduleMap C '' S = S' :=
      ⟨_, Set.image_preimage_eq S' (ι.linEquiv.submoduleMap C).surjective⟩
    have hSU : ∀ Y ∈ S, ((Y : ↥(lieCentralizer 𝔤 (x : A))) : A) ∈ U ∩ (U₀ ∩ ι.orbitNhd) :=
      fun Y hY =>
        hUU' _ (Y : ↥(lieCentralizer 𝔤 (x : A))).2 (by simpa using hS'U _ ⟨Y, hY, rfl⟩)
    have hSm : MeasurableSet S := by
      have := hS'.preimage (hcont C).1
      rwa [Set.preimage_image_eq _ (ι.linEquiv.submoduleMap C).injective] at this
    rw [hmap, ι.preimage_orbitMap_image X C S (fun Y hY => hstay X Y (hSU Y hY).2.1)
      (fun Y hY => (hSU Y hY).2.2),
      hUS S hSm (fun Y hY => (hSU Y hY).1), hsd,
      Set.preimage_image_eq _ (ι.linEquiv.submoduleMap C).injective]

/-- **The orbit measures correspond**, when orbit measures on `𝔤'_y` are unique (`hu'`). -/
theorem orbitMeasure_map (ψ : NontrivialAddChar F)
    (hu' : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' μ →
      IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' ν → μ = ν)
    (O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 (x : A))) :
    orbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ (ι.nilOrbitEquiv hG O) =
      (orbitMeasure (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O).map ι.linEquiv := by
  have key := ι.isOrbitMeasure_map_iff hG ψ O
  unfold orbitMeasure
  by_cases h : ∃ μ, IsOrbitMeasure (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O μ
  · have h' : ∃ μ, IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ
        (ι.nilOrbitEquiv hG O) μ := ⟨_, (key _).mpr h.choose_spec⟩
    rw [dite_eq_left h, dite_eq_left h']
    exact hu' _ _ _ h'.choose_spec ((key _).mpr h.choose_spec)
  · have h' : ¬ ∃ μ, IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ
        (ι.nilOrbitEquiv hG O) μ := by
      rintro ⟨μ', hμ'⟩
      refine h ⟨μ'.map ι.linEquiv.symm, (key _).mp ?_⟩
      rw [Measure.map_map ι.continuous_linEquiv.measurable ι.continuous_linEquiv_symm.measurable,
        show (⇑ι.linEquiv ∘ ⇑ι.linEquiv.symm) = id from funext ι.linEquiv.apply_symm_apply,
        Measure.map_id]
      exact hμ'
    rw [dite_eq_right h, dite_eq_right h', Measure.map_zero]

/-- **Representatives of `f ↦ μ_O(f̂)` are transported**, given that the orbit measures and the
self-dual measures correspond: `j'` represents it for `ι O` iff `j' ∘ ι` does for `O` (change of
variables `X' = ι X` in both integrals; `ι` preserves test functions and the regular sets). -/
theorem isJHat_comp_iff (ψ : NontrivialAddChar F)
    (O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)))
    (hμO : orbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ
        (ι.nilOrbitEquiv hG O) =
      (orbitMeasure (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O).map ι.linEquiv)
    (hμ : selfDualHaar (lieCentralizer 𝔤' (y : A')) b' ψ =
      (selfDualHaar (lieCentralizer 𝔤 (x : A)) b ψ).map ι.linEquiv)
    (j' : ↥(lieCentralizer 𝔤' (y : A')) → ℂ) :
    IsJHat (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ (ι.nilOrbitEquiv hG O) j' ↔
      IsJHat (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O (j' ∘ ι.linEquiv) := by
  have hc := ι.continuous_linEquiv
  have hc' := ι.continuous_linEquiv_symm
  let h : ↥(lieCentralizer 𝔤 (x : A)) ≃ₜ ↥(lieCentralizer 𝔤' (y : A')) :=
    ⟨ι.linEquiv.toEquiv, hc, hc'⟩
  let em := h.toMeasurableEquiv
  have hem : (em : ↥(lieCentralizer 𝔤 (x : A)) → ↥(lieCentralizer 𝔤' (y : A'))) = ι.linEquiv :=
    rfl
  have hR : ∀ Z : ↥(lieCentralizer 𝔤 (x : A)),
      IsRegularSS (lieCentralizer 𝔤' (y : A')) ((ι.linEquiv Z : ↥(lieCentralizer 𝔤' (y : A'))) : A')
        ↔ IsRegularSS (lieCentralizer 𝔤 (x : A)) (Z : A) := fun Z => ι.isRegularSS_iff Z Z.2
  have htest : ∀ f : ↥(lieCentralizer 𝔤' (y : A')) → ℂ, IsTestFn f → IsTestFn (f ∘ ι.linEquiv) :=
    fun f hf => ⟨hf.1.comp_continuous hc, hf.2.comp_homeomorph h⟩
  have htest' : ∀ f : ↥(lieCentralizer 𝔤 (x : A)) → ℂ, IsTestFn f →
      IsTestFn (f ∘ ι.linEquiv.symm) :=
    fun f hf => ⟨hf.1.comp_continuous hc', hf.2.comp_homeomorph h.symm⟩
  have hfour : ∀ f Y, fourierLie (lieCentralizer 𝔤' (y : A')) b' ψ f (ι.linEquiv Y) =
      fourierLie (lieCentralizer 𝔤 (x : A)) b ψ (f ∘ ι.linEquiv) Y := fun f Y => by
    unfold fourierLie fourierWRT
    rw [hμ, ← hem, integral_map_equiv em]
    simp only [hem, Function.comp_apply, ι.restrictForm_linEquiv]
  have hint : ∀ f, ∫ X, fourierLie (lieCentralizer 𝔤' (y : A')) b' ψ f X ∂(orbitMeasure
      (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ (ι.nilOrbitEquiv hG O)) =
      ∫ X, fourierLie (lieCentralizer 𝔤 (x : A)) b ψ (f ∘ ι.linEquiv) X ∂(orbitMeasure
        (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O) := fun f => by
    rw [hμO, ← hem, integral_map_equiv em]
    simp only [hem, hfour]
  have hint2 : ∀ f : ↥(lieCentralizer 𝔤' (y : A')) → ℂ,
      ∫ X, f X * j' X ∂(selfDualHaar (lieCentralizer 𝔤' (y : A')) b' ψ) =
      ∫ X, (f ∘ ι.linEquiv) X * (j' ∘ ι.linEquiv) X ∂(selfDualHaar (lieCentralizer 𝔤 (x : A)) b ψ) :=
    fun f => by rw [hμ, ← hem, integral_map_equiv em]; rfl
  have hli := locallyIntegrable_map_homeomorph h (f := j')
    (μ := selfDualHaar (lieCentralizer 𝔤 (x : A)) b ψ)
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨?_, ?_, fun f hf => ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨?_, ?_, fun f hf => ?_⟩⟩
  · exact h1.comp hc.continuousOn fun Z hZ => (hR Z).mpr hZ
  · rw [hμ] at h2
    exact hli.mp h2
  · have := h3 _ (htest' f hf)
    rw [hint, hint2] at this
    have hff : (f ∘ ι.linEquiv.symm) ∘ ι.linEquiv = f := funext fun Z => by simp
    rwa [hff] at this
  · refine (h1.comp hc'.continuousOn fun Z' hZ' => ?_).congr fun Z' _ => by simp
    have := hR (ι.linEquiv.symm Z')
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.mp hZ'
  · rw [hμ]
    exact hli.mpr h2
  · rw [hint, hint2]
    exact h3 _ (htest f hf)

/-- **Orbit measures and `ĵ` exist on both sides or on neither**, when orbit measures on `𝔤'_y`
are unique: `isOrbitMeasure_map_iff` transports the orbit measures (in both directions, through
`ι` and `ι⁻¹`), and `isJHat_comp_iff` the representatives (`j' ↦ j' ∘ ι`, `j ↦ j ∘ ι⁻¹`). -/
theorem exists_isOrbitMeasure_isJHat_iff (ψ : NontrivialAddChar F)
    (hu' : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' μ →
      IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' ν → μ = ν)
    (O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 (x : A))) :
    ((∃ μ, IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ
        (ι.nilOrbitEquiv hG O) μ) ∧
      ∃ j, IsJHat (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ
        (ι.nilOrbitEquiv hG O) j) ↔
    ((∃ μ, IsOrbitMeasure (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O μ) ∧
      ∃ j, IsJHat (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O j) := by
  have key := ι.isOrbitMeasure_map_iff hG ψ O
  have hJ := ι.isJHat_comp_iff hG ψ O (ι.orbitMeasure_map hG ψ hu' O) (ι.selfDualHaar_map ψ)
  constructor
  · rintro ⟨⟨μ', hμ'⟩, ⟨j', hj'⟩⟩
    refine ⟨⟨μ'.map ι.linEquiv.symm, (key _).mp ?_⟩, ⟨_, (hJ j').mp hj'⟩⟩
    rw [Measure.map_map ι.continuous_linEquiv.measurable ι.continuous_linEquiv_symm.measurable,
      show (⇑ι.linEquiv ∘ ⇑ι.linEquiv.symm) = id from funext ι.linEquiv.apply_symm_apply,
      Measure.map_id]
    exact hμ'
  · rintro ⟨⟨μ, hμ⟩, ⟨j, hj⟩⟩
    refine ⟨⟨_, (key μ).mpr hμ⟩, ⟨j ∘ ι.linEquiv.symm, (hJ _).mpr ?_⟩⟩
    have e : (j ∘ ι.linEquiv.symm) ∘ ι.linEquiv = j := funext fun Z => by simp
    rwa [e]

/-- **`ĵ(ι O, ι X) = ĵ(O, X)`** for `X ∈ 𝔤_x` regular semisimple, when `b'` is nondegenerate on
`𝔤'_y`, the regular semisimple set of `𝔤'_y` is open, and orbit measures on `𝔤'_y` are unique:
the chosen measures correspond (`selfDualHaar_map`, `orbitMeasure_map`), so representatives
correspond (`isJHat_comp_iff`), and two representatives agree on the open regular set
(`eqOn_of_isJHat`). -/
theorem jHat_map (ψ : NontrivialAddChar F)
    (hnd' : (restrictForm (lieCentralizer 𝔤' (y : A')) b').Nondegenerate)
    (hopen' : IsOpen {Z : ↥(lieCentralizer 𝔤' (y : A')) |
      IsRegularSS (lieCentralizer 𝔤' (y : A')) (Z : A')})
    (hu' : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' μ →
      IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' ν → μ = ν)
    (O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)))
    (X : A) (hX : X ∈ lieCentralizer 𝔤 (x : A))
    (hXr : IsRegularSS (lieCentralizer 𝔤 (x : A)) X) :
    jHat (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ (ι.nilOrbitEquiv hG O)
        (ι.lin X) =
      jHat (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O X := by
  have key := ι.isJHat_comp_iff hG ψ O (ι.orbitMeasure_map hG ψ hu' O) (ι.selfDualHaar_map ψ)
  have hX' : ι.lin X ∈ (lieCentralizer 𝔤' (y : A')) := ι.bijOn.mapsTo hX
  have he : ι.linEquiv ⟨X, hX⟩ = ⟨ι.lin X, hX'⟩ := rfl
  unfold jHat
  by_cases h : ∃ j, IsJHat (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O j
  · have hj' : IsJHat (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ
        (ι.nilOrbitEquiv hG O) (h.choose ∘ ι.linEquiv.symm) := (key _).mpr (by
      have : (h.choose ∘ ι.linEquiv.symm) ∘ ι.linEquiv = h.choose := by
        funext Z; simp
      rw [this]; exact h.choose_spec)
    have h' : ∃ j, IsJHat (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ
        (ι.nilOrbitEquiv hG O) j := ⟨_, hj'⟩
    rw [dite_eq_left h, dite_eq_left h', dite_eq_left hX, dite_eq_left hX']
    -- the instances on `𝔤'_y` needed by `eqOn_of_isJHat`
    obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology (lieCentralizer 𝔤' (y : A'))
    haveI := t2Space_of_moduleTopology F A'
    haveI := isTopologicalAddGroup_lieSubalgebra (lieCentralizer 𝔤' (y : A'))
    have hμ := isSelfDual_selfDualHaar_of_nondegenerate (lieCentralizer 𝔤' (y : A')) hnd' ψ
    haveI := hμ.1
    have hreg : (⟨ι.lin X, hX'⟩ : ↥(lieCentralizer 𝔤' (y : A'))) ∈
        {Z : ↥(lieCentralizer 𝔤' (y : A')) | IsRegularSS (lieCentralizer 𝔤' (y : A')) (Z : A')} :=
      (ι.isRegularSS_iff X hX).mpr hXr
    rw [eqOn_of_isJHat hμ h'.choose_spec hj' hopen' le_rfl hreg, Function.comp_apply, ← he,
      LinearEquiv.symm_apply_apply]
  · have h' : ¬ ∃ j, IsJHat (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ (ι.nilOrbitEquiv hG O) j :=
      fun ⟨j', hj'⟩ => h ⟨_, (key j').mp hj'⟩
    rw [dite_eq_right h, dite_eq_right h']

include ι in
/-- The regular semisimple set of `𝔤'_y` is open if that of `𝔤_x` is. -/
theorem isOpen_setOf_isRegularSS (hopen : IsOpen {Z : ↥(lieCentralizer 𝔤 (x : A)) |
    IsRegularSS (lieCentralizer 𝔤 (x : A)) (Z : A)}) :
    IsOpen {Z : ↥(lieCentralizer 𝔤' (y : A')) |
      IsRegularSS (lieCentralizer 𝔤' (y : A')) (Z : A')} := by
  convert hopen.preimage ι.continuous_linEquiv_symm using 1
  ext Z
  have := ι.isRegularSS_iff _ (ι.linEquiv.symm Z).2
  rw [← ι.linEquiv_apply, LinearEquiv.apply_symm_apply] at this
  exact this

include ι hG in
/-- Orbit measures on `𝔤'_y` are unique if those on `𝔤_x` are. -/
theorem isOrbitMeasure_unique (ψ : NontrivialAddChar F)
    (hu : ∀ O μ ν, IsOrbitMeasure (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O μ →
      IsOrbitMeasure (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O ν → μ = ν)
    (O' : NilOrbit (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')))
    (μ ν : Measure ↥(lieCentralizer 𝔤' (y : A')))
    (hμ : IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' μ)
    (hν : IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' ν) :
    μ = ν := by
  obtain ⟨O, rfl⟩ := (ι.nilOrbitEquiv hG).surjective O'
  have hid : ∀ ρ : Measure ↥(lieCentralizer 𝔤' (y : A')),
      (ρ.map ι.linEquiv.symm).map ι.linEquiv = ρ := fun ρ => by
    rw [Measure.map_map ι.continuous_linEquiv.measurable ι.continuous_linEquiv_symm.measurable,
      show (⇑ι.linEquiv ∘ ⇑ι.linEquiv.symm) = id from funext ι.linEquiv.apply_symm_apply,
      Measure.map_id]
  rw [← hid μ] at hμ ⊢
  rw [← hid ν] at hν ⊢
  rw [hu O _ _ ((ι.isOrbitMeasure_map_iff hG ψ O _).mp hμ)
    ((ι.isOrbitMeasure_map_iff hG ψ O _).mp hν)]

/-- **`jHat_map` for data `(H, 𝔥)`, `(H', 𝔥')` equal to `(G_x, 𝔤_x)`, `(G'_y, 𝔤'_y)`**, as for
`x = 1`, `y = 1`, where `G_1 = G` and `𝔤_1 = 𝔤`. -/
theorem jHat_map_of_eq (ψ : NontrivialAddChar F) {H : Subgroup Aˣ} {𝔥 : LieSubalgebra F A}
    {H' : Subgroup A'ˣ} {𝔥' : LieSubalgebra F A'} (hH : H = grpCentralizer G x)
    (h𝔥 : 𝔥 = lieCentralizer 𝔤 (x : A)) (hH' : grpCentralizer G' y = H')
    (h𝔥' : lieCentralizer 𝔤' (y : A') = 𝔥') (hnd' : (restrictForm 𝔥' b').Nondegenerate)
    (hopen' : IsOpen {Z : ↥𝔥' | IsRegularSS 𝔥' (Z : A')})
    (hu' : ∀ O' μ ν, IsOrbitMeasure H' 𝔥' b' ψ O' μ → IsOrbitMeasure H' 𝔥' b' ψ O' ν → μ = ν)
    (O : NilOrbit H 𝔥) {X : A} (hX : X ∈ 𝔥) (hXr : IsRegularSS 𝔥 X) :
    jHat H' 𝔥' b' ψ (nilOrbitCongr hH' h𝔥' (ι.nilOrbitEquiv hG (nilOrbitCongr hH h𝔥 O)))
        (ι.lin X) = jHat H 𝔥 b ψ O X := by
  subst hH h𝔥 hH' h𝔥'
  exact ι.jHat_map hG ψ hnd' hopen' hu' O X hX hXr

/-- `jHat_map_of_eq` when the regular semisimple set of `𝔥`, instead of `𝔥'`, is open and orbit
measures on `𝔥`, instead of `𝔥'`, are unique. -/
theorem jHat_map_of_eq_left (ψ : NontrivialAddChar F) {H : Subgroup Aˣ} {𝔥 : LieSubalgebra F A}
    {H' : Subgroup A'ˣ} {𝔥' : LieSubalgebra F A'} (hH : H = grpCentralizer G x)
    (h𝔥 : 𝔥 = lieCentralizer 𝔤 (x : A)) (hH' : grpCentralizer G' y = H')
    (h𝔥' : lieCentralizer 𝔤' (y : A') = 𝔥') (hnd' : (restrictForm 𝔥' b').Nondegenerate)
    (hopen : IsOpen {Z : ↥𝔥 | IsRegularSS 𝔥 (Z : A)})
    (hu : ∀ O μ ν, IsOrbitMeasure H 𝔥 b ψ O μ → IsOrbitMeasure H 𝔥 b ψ O ν → μ = ν)
    (O : NilOrbit H 𝔥) {X : A} (hX : X ∈ 𝔥) (hXr : IsRegularSS 𝔥 X) :
    jHat H' 𝔥' b' ψ (nilOrbitCongr hH' h𝔥' (ι.nilOrbitEquiv hG (nilOrbitCongr hH h𝔥 O)))
        (ι.lin X) = jHat H 𝔥 b ψ O X := by
  subst hH h𝔥 hH' h𝔥'
  exact ι.jHat_map hG ψ hnd' (ι.isOpen_setOf_isRegularSS hopen)
    (ι.isOrbitMeasure_unique hG ψ hu) O X hX hXr

/-- **Change of variables in `μ_O(f̂)`**: `μ_{ι O}(f̂') = μ_O((f' ∘ ι)^)`, when orbit measures on
`𝔤'_y` are unique (`orbitMeasure_map`, `selfDualHaar_map`). -/
theorem integral_fourierLie_orbitMeasure_nilOrbitEquiv (ψ : NontrivialAddChar F)
    (hu' : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' μ →
      IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' ν → μ = ν)
    (O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)))
    (f' : ↥(lieCentralizer 𝔤' (y : A')) → ℂ) :
    ∫ X, fourierLie (lieCentralizer 𝔤' (y : A')) b' ψ f' X ∂(orbitMeasure
        (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ (ι.nilOrbitEquiv hG O)) =
      ∫ X, fourierLie (lieCentralizer 𝔤 (x : A)) b ψ (f' ∘ ι.linEquiv) X ∂(orbitMeasure
        (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O) := by
  have hc := ι.continuous_linEquiv
  have hc' := ι.continuous_linEquiv_symm
  let h : ↥(lieCentralizer 𝔤 (x : A)) ≃ₜ ↥(lieCentralizer 𝔤' (y : A')) :=
    ⟨ι.linEquiv.toEquiv, hc, hc'⟩
  let em := h.toMeasurableEquiv
  have hem : (em : ↥(lieCentralizer 𝔤 (x : A)) → ↥(lieCentralizer 𝔤' (y : A'))) = ι.linEquiv :=
    rfl
  have hfour : ∀ Y, fourierLie (lieCentralizer 𝔤' (y : A')) b' ψ f' (ι.linEquiv Y) =
      fourierLie (lieCentralizer 𝔤 (x : A)) b ψ (f' ∘ ι.linEquiv) Y := fun Y => by
    unfold fourierLie fourierWRT
    rw [ι.selfDualHaar_map ψ, ← hem, integral_map_equiv em]
    simp only [hem, Function.comp_apply, ι.restrictForm_linEquiv]
  rw [ι.orbitMeasure_map hG ψ hu' O, ← hem, integral_map_equiv em]
  simp only [hem, hfour]

include hG in
/-- **Transport of a vanishing statement for the regular nilpotent orbital integrals.** If
`∑_{O' ∈ Nil_reg(𝔤'_y)} μ_{O'}(f̂') = 0` for every test function `f'` vanishing off `Ω'`, `ι`
maps `Ω` into `Ω'`, and `𝔤_x` has at most one regular nilpotent orbit, then `μ_O(f̂) = 0` for the
regular nilpotent orbit `O` of `𝔤_x` and every test function `f` vanishing off `Ω`: the regular
nilpotent orbits correspond (`nilOrbitEquiv_mem_nilReg_iff`), so the sum for `f' = f ∘ ι⁻¹` has the
single term `μ_{ι O}(f̂') = μ_O(f̂)` (`integral_fourierLie_orbitMeasure_nilOrbitEquiv`). -/
theorem integral_fourierLie_orbitMeasure_eq_zero_of_finsum (ψ : NontrivialAddChar F)
    (hG' : ∀ g ∈ G', ∀ Y ∈ 𝔤', (g : A') * Y * (↑g⁻¹ : A') ∈ 𝔤')
    (hu' : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' μ →
      IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O' ν → μ = ν)
    {Ω : Set A} {Ω' : Set A'} (hΩ : ∀ X ∈ lieCentralizer 𝔤 (x : A), X ∈ Ω → ι.lin X ∈ Ω')
    (hsub : (NilReg (grpCentralizer G x) (lieCentralizer 𝔤 (x : A))).Subsingleton)
    (H' : ∀ f' : ↥(lieCentralizer 𝔤' (y : A')) → ℂ, IsTestFn f' →
      (∀ Y, f' Y ≠ 0 → (Y : A') ∈ Ω') →
      ∑ᶠ O' ∈ NilReg (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')),
        ∫ X, fourierLie (lieCentralizer 𝔤' (y : A')) b' ψ f' X ∂(orbitMeasure
          (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) b' ψ O') = 0)
    {O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 (x : A))}
    (hO : O ∈ NilReg (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)))
    (f : ↥(lieCentralizer 𝔤 (x : A)) → ℂ) (hf : IsTestFn f)
    (hfΩ : ∀ X, f X ≠ 0 → (X : A) ∈ Ω) :
    ∫ X, fourierLie (lieCentralizer 𝔤 (x : A)) b ψ f X ∂(orbitMeasure
      (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O) = 0 := by
  have hc := ι.continuous_linEquiv
  have hc' := ι.continuous_linEquiv_symm
  let h : ↥(lieCentralizer 𝔤 (x : A)) ≃ₜ ↥(lieCentralizer 𝔤' (y : A')) :=
    ⟨ι.linEquiv.toEquiv, hc, hc'⟩
  have hf' : IsTestFn (f ∘ ι.linEquiv.symm) :=
    ⟨hf.1.comp_continuous hc', hf.2.comp_homeomorph h.symm⟩
  have hf'Ω : ∀ Y, (f ∘ ι.linEquiv.symm) Y ≠ 0 → ((Y : ↥(lieCentralizer 𝔤' (y : A'))) : A') ∈ Ω' :=
    fun Y hY => by
      have e : ((ι.linEquiv (ι.linEquiv.symm Y) : ↥(lieCentralizer 𝔤' (y : A'))) : A') = Y :=
        congrArg Subtype.val (ι.linEquiv.apply_symm_apply Y)
      rw [← e]
      exact hΩ _ (ι.linEquiv.symm Y).2 (hfΩ _ hY)
  have hmem : ι.nilOrbitEquiv hG O ∈ NilReg (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A')) :=
    (ι.nilOrbitEquiv_mem_nilReg_iff hG hG' O).mpr hO
  have hsub' : (NilReg (grpCentralizer G' y) (lieCentralizer 𝔤' (y : A'))).Subsingleton := by
    intro O₁ h₁ O₂ h₂
    obtain ⟨P₁, rfl⟩ := (ι.nilOrbitEquiv hG).surjective O₁
    obtain ⟨P₂, rfl⟩ := (ι.nilOrbitEquiv hG).surjective O₂
    rw [ι.nilOrbitEquiv_mem_nilReg_iff hG hG'] at h₁ h₂
    rw [hsub h₁ h₂]
  have := H' _ hf' hf'Ω
  rw [hsub'.eq_singleton_of_mem hmem, finsum_mem_singleton,
    ι.integral_fourierLie_orbitMeasure_nilOrbitEquiv hG ψ hu' O] at this
  have hff : (f ∘ ι.linEquiv.symm) ∘ ι.linEquiv = f := funext fun Z => by simp
  rwa [hff] at this

end CentralizerIso

end GSpinGGP
