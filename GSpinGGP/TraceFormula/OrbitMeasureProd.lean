/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.FourierSelfDual
import GSpinGGP.Foundations.LieIdealSum
import GSpinGGP.TraceFormula.JHatCentralRestrict

/-!
# Orbit measures on a sum of two commuting ideals

Let `𝔥 = 𝔪₁ ⊕ 𝔪₂` be a sum of two commuting ideals on which `G` acts independently
(`IsIdealSum`), and let `b` be an invariant form, nondegenerate on `𝔥`, for which `𝔪₁ ⊥ 𝔪₂`.
The nilpotent orbits of `𝔥` are the sums `O₁ + O₂` (`IsIdealSum.nilOrbitEquiv`), and the orbit
measure of `O₁ + O₂` is the image of the product of the orbit measures of `O₁` and `O₂` under
`(Y₁, Y₂) ↦ Y₁ + Y₂` (BP §1.6 normalizations; Thesis §5.2 for `𝔤⁰ = so(W) ⊕ so(V)`).

* `kirillovForm_compl₁₂_nondegenerate`: the Kirillov form `b(·, [X, ·])` of an invariant
  nondegenerate form is nondegenerate on a complement of `𝔤_X`;
* `selfDualMeasure_eq_map_prod`: self-dual measures of an orthogonal sum are products;
* `IsOrbitMeasure.sigmaFinite`: orbit measures are σ-finite;
* `IsIdealSum.exists_nhds_orbitMap_add`: `e^{Y₁+Y₂}(X₁+X₂)e^{-(Y₁+Y₂)} =
  e^{Y₁}X₁e^{-Y₁} + e^{Y₂}X₂e^{-Y₂}` for `Yᵢ` near `0`;
* `IsIdealSum.isOrbitMeasure_eq_map_prod`: `μ_{O₁+O₂} = (μ_{O₁} × μ_{O₂}) ∘ (+)⁻¹`.
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] {A : Type*} [Ring A] [Algebra F A]

section Kirillov

/-- **The Kirillov form on a complement of the centralizer is nondegenerate**: if `b` is
nondegenerate on `𝔤` and invariant (`b([X, Y], Z) = b(X, [Y, Z])`), then
`ω_X(Y, Z) = b(Y, [X, Z]) = b([Y, X], Z)` vanishes identically in `Y` (or in `Z`) only for
`Y ∈ 𝔤_X` (or `Z ∈ 𝔤_X`), while `ω_X(·, 𝔤_X) = ω_X(𝔤_X, ·) = 0`. -/
theorem kirillovForm_compl₁₂_nondegenerate {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} (hnd : (restrictForm 𝔤 b).Nondegenerate)
    (hinv : ∀ X Y Z : A, b (X * Y - Y * X) Z = b X (Y * Z - Z * Y)) (X : ↥𝔤)
    {C : Submodule F ↥𝔤} (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔤 X))) :
    ((kirillovForm 𝔤 b X).compl₁₂ C.subtype C.subtype).Nondegenerate := by
  have hω : ∀ Y Z : ↥𝔤,
      kirillovForm 𝔤 b X Y Z = b ((Y : A) * (X : A) - (X : A) * Y) (Z : A) := by
    intro Y Z
    rw [hinv]
    rfl
  have hker : ∀ k ∈ LinearMap.ker (LieAlgebra.ad F ↥𝔤 X), (X : A) * k - k * X = 0 := by
    intro k hk
    exact congrArg Subtype.val (LinearMap.mem_ker.mp hk)
  have hdec : ∀ W : ↥𝔤, ∃ c ∈ C, ∃ k ∈ LinearMap.ker (LieAlgebra.ad F ↥𝔤 X), c + k = W :=
    fun W => Submodule.mem_sup.mp (hC.sup_eq_top ▸ Submodule.mem_top)
  -- an element of `C` commuting with `X` is `0`
  have hC0 : ∀ Y : ↥C, (X : A) * ((Y : ↥𝔤) : A) - ((Y : ↥𝔤) : A) * X = 0 → Y = 0 := by
    intro Y hY
    have hk : (Y : ↥𝔤) ∈ LinearMap.ker (LieAlgebra.ad F ↥𝔤 X) :=
      LinearMap.mem_ker.mpr (Subtype.ext hY)
    exact Subtype.ext (Submodule.disjoint_def.mp hC.disjoint _ Y.2 hk)
  refine ⟨fun Y hY => ?_, fun Z hZ => ?_⟩
  · -- `b([Y, X], ·) = 0` on `𝔤`
    have hall : ∀ W : ↥𝔤, restrictForm 𝔤 b ⟨_, 𝔤.lie_mem (Y : ↥𝔤).2 X.2⟩ W = 0 := by
      intro W
      obtain ⟨c, hc, k, hk, rfl⟩ := hdec W
      change b ((Y : A) * (X : A) - (X : A) * Y) ((c + k : ↥𝔤) : A) = 0
      rw [← hω, map_add, show kirillovForm 𝔤 b X (Y : ↥𝔤) c = 0 from hY ⟨c, hc⟩]
      change 0 + b ((Y : ↥𝔤) : A) ((X : A) * k - k * X) = 0
      rw [hker k hk, map_zero, zero_add]
    have h0 := congrArg Subtype.val (hnd.1 _ hall)
    refine hC0 Y ?_
    change ((Y : ↥𝔤) : A) * X - X * ((Y : ↥𝔤) : A) = 0 at h0
    rw [← neg_sub, h0, neg_zero]
  · -- `b(·, [X, Z]) = 0` on `𝔤`
    have hall : ∀ W : ↥𝔤,
        restrictForm 𝔤 b W ⟨_, 𝔤.lie_mem X.2 (Z : ↥𝔤).2⟩ = 0 := by
      intro W
      obtain ⟨c, hc, k, hk, rfl⟩ := hdec W
      change b ((c : A) + (k : A)) ((X : A) * Z - Z * X) = 0
      rw [map_add, LinearMap.add_apply,
        show b (c : A) ((X : A) * Z - Z * X) = 0 from hZ ⟨c, hc⟩]
      have := hω k Z
      change b (k : A) ((X : A) * Z - Z * X) = _ at this
      rw [this, ← neg_sub, hker k hk, neg_zero, map_zero, LinearMap.zero_apply, add_zero]
    exact hC0 Z (congrArg Subtype.val (hnd.2 _ hall))

end Kirillov

section SelfDualProd

variable [PAdicField F]

/-- For a nondegenerate form, `selfDualMeasure` is self-dual (it exists, `exists_isSelfDual`). -/
theorem isSelfDual_selfDualMeasure {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V]
    [BorelSpace V] {B : LinearMap.BilinForm F V} (hB : B.Nondegenerate) (ψ : NontrivialAddChar F) :
    IsSelfDual (selfDualMeasure B ψ) B ψ := by
  have h := exists_isSelfDual B hB ψ
  unfold selfDualMeasure
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- **Self-dual measures of an orthogonal sum**: if `e : V₁ × V₂ ≃ V` carries `B₁ ⊕ B₂` to `B`,
with `B₁`, `B₂` nondegenerate, the self-dual measure of `B` is the image of the product of those
of `B₁` and `B₂` (`isSelfDual_prod`, uniqueness `isSelfDual_unique`). -/
theorem selfDualMeasure_eq_map_prod {V₁ V₂ V : Type*}
    [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁] [TopologicalSpace V₁]
    [IsModuleTopology F V₁] [MeasurableSpace V₁] [BorelSpace V₁]
    [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂] [TopologicalSpace V₂]
    [IsModuleTopology F V₂] [MeasurableSpace V₂] [BorelSpace V₂]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
    [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]
    (e : (V₁ × V₂) ≃ₗ[F] V) {B₁ : LinearMap.BilinForm F V₁} {B₂ : LinearMap.BilinForm F V₂}
    {B : LinearMap.BilinForm F V} (hB : ∀ u v, B (e u) (e v) = B₁ u.1 v.1 + B₂ u.2 v.2)
    (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate) (ψ : NontrivialAddChar F) :
    selfDualMeasure B ψ = ((selfDualMeasure B₁ ψ).prod (selfDualMeasure B₂ ψ)).map e := by
  haveI := secondCountableTopology_of_finiteDimensional F V₁
  haveI := secondCountableTopology_of_finiteDimensional F V₂
  haveI := IsModuleTopology.isTopologicalAddGroup F V₁
  haveI := IsModuleTopology.isTopologicalAddGroup F V₂
  haveI := IsModuleTopology.isTopologicalAddGroup F V
  have hprod := isSelfDual_prod hB₁ hB₂ (isSelfDual_selfDualMeasure hB₁ ψ)
    (isSelfDual_selfDualMeasure hB₂ ψ)
  have hc : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hc' : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hmap := IsSelfDual.map e hc hc' (B := LinearMap.BilinForm.prod B₁ B₂) (B' := B)
    (fun u v => by rw [hB, LinearMap.BilinForm.prod_apply]) hprod
  have hB' : B.Nondegenerate := by
    have hpnd : (LinearMap.BilinForm.prod B₁ B₂).Nondegenerate := by
      refine ⟨fun u hu => Prod.ext (hB₁.1 _ fun y => ?_) (hB₂.1 _ fun y => ?_),
        fun v hv => Prod.ext (hB₁.2 _ fun x => ?_) (hB₂.2 _ fun x => ?_)⟩
      · simpa [LinearMap.BilinForm.prod_apply] using hu (y, 0)
      · simpa [LinearMap.BilinForm.prod_apply] using hu (0, y)
      · simpa [LinearMap.BilinForm.prod_apply] using hv (x, 0)
      · simpa [LinearMap.BilinForm.prod_apply] using hv (0, x)
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have := hpnd.1 (e.symm x) fun v => by
        rw [LinearMap.BilinForm.prod_apply, ← hB, LinearEquiv.apply_symm_apply]
        exact hx _
      simpa using congrArg e this
    · have := hpnd.2 (e.symm y) fun u => by
        rw [LinearMap.BilinForm.prod_apply, ← hB, LinearEquiv.apply_symm_apply]
        exact hy _
      simpa using congrArg e this
  exact isSelfDual_unique (isSelfDual_selfDualMeasure hB' ψ) hmap

end SelfDualProd

section OrbitMeasure

variable [PAdicField F] [Module.Finite F A] [TopologicalSpace A] [IsModuleTopology F A]

/-- A subspace of a Lie subalgebra carries the module topology. -/
theorem isModuleTopology_submodule_lieSubalgebra (𝔤 : LieSubalgebra F A) (C : Submodule F ↥𝔤) :
    IsModuleTopology F ↥C := by
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔤
  haveI := isModuleTopology_lieSubalgebra 𝔤
  haveI : ContinuousSMul F ↥𝔤 := IsModuleTopology.toContinuousSMul F ↥𝔤
  exact isModuleTopologyOfFiniteDimensional (𝕜 := F)

variable (F) in
/-- The chart `Y ↦ e^Y X e^{-Y}` maps `𝔤` to `𝔤` near `0`, uniformly in `𝔤`. -/
theorem exists_nhds_orbitMap_mem :
    ∃ U ∈ 𝓝 (0 : A), ∀ 𝔤 : LieSubalgebra F A, ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, Y ∈ U → orbitMap F X Y ∈ 𝔤 := by
  obtain ⟨Um, hUm, hmem⟩ := exists_nhds_expA_conj_mem (F := F) (A := A)
  refine ⟨Um, hUm, fun 𝔤 X hX Y hY hYU => hmem Y hYU 𝔤.toSubmodule (fun r hr => ?_) X hX⟩
  have := 𝔤.lie_mem hY hr
  rwa [Ring.lie_def] at this

/-- **Invariant measures are invariant under the conjugation maps**: in the form of
`IsOrbitMeasure`, `G`-invariance of `μ` says `μ ∘ Ad(g)⁻¹ = μ`. -/
theorem map_conj_eq_of_conj_invariant {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) {μ : Measure ↥𝔤}
    (hμG : ∀ g ∈ G, ∀ S : Set ↥𝔤, MeasurableSet S →
      μ (Subtype.val ⁻¹' (conjAd F g ⁻¹' (Subtype.val '' S))) = μ S) {g : Aˣ} (hg : g ∈ G) :
    μ.map (fun Z : ↥𝔤 => (⟨(g : A) * Z * (↑g⁻¹ : A), hG g hg Z Z.2⟩ : ↥𝔤)) = μ := by
  letI := isTopologicalRing_of_moduleTopology F A
  have hc : Continuous (fun Z : ↥𝔤 => (⟨(g : A) * Z * (↑g⁻¹ : A), hG g hg Z Z.2⟩ : ↥𝔤)) :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtypeVal).mul continuous_const) _
  ext S hS
  rw [Measure.map_apply hc.measurable hS, ← hμG g hg S hS]
  congr 1
  ext Z
  simp only [Set.mem_preimage, conjAd_apply, Set.mem_image]
  constructor
  · intro hZ
    exact ⟨_, hZ, rfl⟩
  · rintro ⟨W, hW, hWZ⟩
    rwa [show (⟨_, hG g hg Z Z.2⟩ : ↥𝔤) = W from Subtype.ext hWZ.symm]

/-- **Orbit measures are σ-finite** (given local surjectivity of one chart at one point): the orbit
is covered by countably many translates of a compact chart image, of finite measure
(`sigmaFinite_of_conj_invariant`). -/
theorem IsOrbitMeasure.sigmaFinite {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) {b : LinearMap.BilinForm F A}
    {ψ : NontrivialAddChar F} {O : NilOrbit G 𝔤} {X₀ : ↥𝔤} (hX₀ : X₀ ∈ nilOrbitSet O)
    {C : Submodule F ↥𝔤} (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔤 X₀)))
    (hsurj : ∀ U ∈ 𝓝 (0 : A), ∀ᶠ k : ↥G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥𝔤) : A) ∈ U ∧
      ((k : Aˣ) : A) * (X₀ : A) * (((k : Aˣ)⁻¹ : Aˣ) : A) = orbitMap F (X₀ : A) ((Y : ↥𝔤) : A))
    {μ : Measure ↥𝔤} (hμ : IsOrbitMeasure G 𝔤 b ψ O μ) : SigmaFinite μ := by
  haveI := t2Space_of_moduleTopology F A
  letI := isTopologicalRing_of_moduleTopology F A
  haveI : ContinuousSMul F A := IsModuleTopology.toContinuousSMul F A
  obtain ⟨U, hU, hμC⟩ := hμ.2.2 X₀ hX₀ C hC
  obtain ⟨K, hK, hKU, hKc, hVc, hpiece⟩ := exists_orbitMap_chartPiece F X₀ C hU
  set VA : Set A := orbitMap F (X₀ : A) '' ((C.map 𝔤.incl.toLinearMap : Set A) ∩ K)
  have hVm : MeasurableSet (Subtype.val ⁻¹' VA : Set ↥𝔤) :=
    (hVc.isClosed.preimage continuous_subtypeVal).measurableSet
  have hN : ∀ᶠ k : ↥G in 𝓝 1, ((k : Aˣ) : A) * (X₀ : A) * (((k : Aˣ)⁻¹ : Aˣ) : A) ∈ VA := by
    filter_upwards [hsurj K hK] with k ⟨Y, hYK, hYeq⟩
    exact ⟨((Y : ↥𝔤) : A), ⟨Submodule.mem_map.mpr ⟨Y, Y.2, rfl⟩, hYK⟩, hYeq.symm⟩
  refine sigmaFinite_of_conj_invariant hG hX₀ hVm hN hμ.1 hμ.2.1 ?_
  obtain ⟨S, hSm, hSK, hSeq⟩ := hpiece _ hVm subset_rfl
  rw [← hSeq, hμC S hSm fun Y hY => hKU (hSK Y hY)]
  -- `S` lies in the compact set `C ∩ K`
  set ι : ↥C → A := fun Y => ((Y : ↥𝔤) : A) with hι
  have hind : IsInducing ι := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have hrange : Set.range ι = (C.map 𝔤.incl.toLinearMap : Set A) := by
    ext x
    constructor
    · rintro ⟨Y, rfl⟩
      exact Submodule.mem_map.mpr ⟨Y, Y.2, rfl⟩
    · intro hx
      obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hx
      exact ⟨⟨c, hc⟩, rfl⟩
  have hCK : IsCompact (ι ⁻¹' K) :=
    hind.isCompact_preimage (hrange ▸ Submodule.isClosed_of_finiteDimensional _) hKc
  haveI : IsFiniteMeasureOnCompacts
      (selfDualMeasure ((kirillovForm 𝔤 b X₀).compl₁₂ C.subtype C.subtype) ψ) := by
    unfold selfDualMeasure
    split_ifs with hsd
    · haveI := hsd.choose_spec.1
      infer_instance
    · infer_instance
  exact ((measure_mono fun Y hY => hSK Y hY).trans_lt hCK.measure_lt_top).ne

namespace IsIdealSum

variable {G : Subgroup Aˣ} {𝔥 𝔪₁ 𝔪₂ : LieSubalgebra F A} (h : IsIdealSum G 𝔥 𝔪₁ 𝔪₂)
include h

/-- An invariant form orthogonal across the summands stays nondegenerate on `𝔪₁`. -/
theorem restrictForm_nondegenerate_left {b : LinearMap.BilinForm F A}
    (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0)
    (hnd : (restrictForm 𝔥 b).Nondegenerate) : (restrictForm 𝔪₁ b).Nondegenerate := by
  refine ⟨fun Y hY => ?_, fun Y hY => ?_⟩
  · have := hnd.1 ⟨Y, h.le₁ Y.2⟩ fun W => by
      obtain ⟨W₁, hW₁, W₂, hW₂, e⟩ := h.exists_add W.2
      change b (Y : A) (W : A) = 0
      rw [← e, map_add, (horth _ Y.2 _ hW₂).1, add_zero]
      exact hY ⟨W₁, hW₁⟩
    have h0 : (Y : A) = 0 := congrArg Subtype.val this
    exact Subtype.ext h0
  · have := hnd.2 ⟨Y, h.le₁ Y.2⟩ fun W => by
      obtain ⟨W₁, hW₁, W₂, hW₂, e⟩ := h.exists_add W.2
      change b (W : A) (Y : A) = 0
      rw [← e, map_add, LinearMap.add_apply, (horth _ Y.2 _ hW₂).2, add_zero]
      exact hY ⟨W₁, hW₁⟩
    have h0 : (Y : A) = 0 := congrArg Subtype.val this
    exact Subtype.ext h0

theorem restrictForm_nondegenerate_right {b : LinearMap.BilinForm F A}
    (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0)
    (hnd : (restrictForm 𝔥 b).Nondegenerate) : (restrictForm 𝔪₂ b).Nondegenerate :=
  h.symm.restrictForm_nondegenerate_left (fun a ha c hc => (horth c hc a ha).symm) hnd

/-- `ad (X₁ + X₂) (Z₁ + Z₂) = ad X₁ Z₁ + ad X₂ Z₂`. -/
theorem ad_sumEquiv (X Z : ↥𝔪₁ × ↥𝔪₂) :
    LieAlgebra.ad F ↥𝔥 (h.sumEquiv X) (h.sumEquiv Z) =
      h.sumEquiv (LieAlgebra.ad F ↥𝔪₁ X.1 Z.1, LieAlgebra.ad F ↥𝔪₂ X.2 Z.2) := by
  apply Subtype.ext
  change ((X.1 : A) + X.2) * ((Z.1 : A) + Z.2) - ((Z.1 : A) + Z.2) * ((X.1 : A) + X.2) =
    ((X.1 : A) * Z.1 - Z.1 * X.1) + ((X.2 : A) * Z.2 - Z.2 * X.2)
  exact h.commutator_add X.1.2 X.2.2 Z.1.2 Z.2.2

/-- **Complements of centralizers add up**: if `Cᵢ` is a complement of `(𝔪ᵢ)_{Xᵢ}`, then
`C₁ ⊕ C₂` is a complement of `𝔥_{X₁ + X₂}`. -/
theorem isCompl_map_prod_ker_ad (X : ↥𝔪₁ × ↥𝔪₂) {C₁ : Submodule F ↥𝔪₁}
    {C₂ : Submodule F ↥𝔪₂} (hC₁ : IsCompl C₁ (LinearMap.ker (LieAlgebra.ad F ↥𝔪₁ X.1)))
    (hC₂ : IsCompl C₂ (LinearMap.ker (LieAlgebra.ad F ↥𝔪₂ X.2))) :
    IsCompl ((C₁.prod C₂).map h.sumEquiv.toLinearMap)
      (LinearMap.ker (LieAlgebra.ad F ↥𝔥 (h.sumEquiv X))) := by
  have hker : ∀ Z : ↥𝔪₁ × ↥𝔪₂,
      h.sumEquiv Z ∈ LinearMap.ker (LieAlgebra.ad F ↥𝔥 (h.sumEquiv X)) ↔
        Z.1 ∈ LinearMap.ker (LieAlgebra.ad F ↥𝔪₁ X.1) ∧
          Z.2 ∈ LinearMap.ker (LieAlgebra.ad F ↥𝔪₂ X.2) := by
    intro Z
    simp only [LinearMap.mem_ker, h.ad_sumEquiv, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero]
  constructor
  · rw [Submodule.disjoint_def]
    intro W hW hWk
    obtain ⟨Z, ⟨hZ₁, hZ₂⟩, rfl⟩ := Submodule.mem_map.mp hW
    obtain ⟨k₁, k₂⟩ := (hker Z).mp hWk
    have e₁ := Submodule.disjoint_def.mp hC₁.disjoint _ hZ₁ k₁
    have e₂ := Submodule.disjoint_def.mp hC₂.disjoint _ hZ₂ k₂
    rw [show Z = 0 from Prod.ext e₁ e₂, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro W _
    obtain ⟨c₁, hc₁, k₁, hk₁, e₁⟩ := Submodule.mem_sup.mp
      (hC₁.sup_eq_top ▸ Submodule.mem_top : (h.sumEquiv.symm W).1 ∈ C₁ ⊔ _)
    obtain ⟨c₂, hc₂, k₂, hk₂, e₂⟩ := Submodule.mem_sup.mp
      (hC₂.sup_eq_top ▸ Submodule.mem_top : (h.sumEquiv.symm W).2 ∈ C₂ ⊔ _)
    refine Submodule.mem_sup.mpr ⟨h.sumEquiv (c₁, c₂),
      Submodule.mem_map.mpr ⟨(c₁, c₂), ⟨hc₁, hc₂⟩, rfl⟩, h.sumEquiv (k₁, k₂),
      (hker _).mpr ⟨hk₁, hk₂⟩, ?_⟩
    rw [← map_add, Prod.mk_add_mk, e₁, e₂, Prod.mk.eta, LinearEquiv.apply_symm_apply]

/-- **Kirillov forms add up** when `b` is orthogonal across the summands:
`ω_{X₁+X₂}(Y₁ + Y₂, Z₁ + Z₂) = ω_{X₁}(Y₁, Z₁) + ω_{X₂}(Y₂, Z₂)`. -/
theorem kirillovForm_sumEquiv {b : LinearMap.BilinForm F A}
    (horth : ∀ a ∈ 𝔪₁, ∀ c ∈ 𝔪₂, b a c = 0 ∧ b c a = 0) (X u v : ↥𝔪₁ × ↥𝔪₂) :
    kirillovForm 𝔥 b (h.sumEquiv X) (h.sumEquiv u) (h.sumEquiv v) =
      kirillovForm 𝔪₁ b X.1 u.1 v.1 + kirillovForm 𝔪₂ b X.2 u.2 v.2 := by
  change restrictForm 𝔥 b (h.sumEquiv u)
    (LieAlgebra.ad F ↥𝔥 (h.sumEquiv X) (h.sumEquiv v)) = _
  rw [h.ad_sumEquiv]
  change b ((u.1 : A) + u.2) (((LieAlgebra.ad F ↥𝔪₁ X.1 v.1 : ↥𝔪₁) : A) +
      ((LieAlgebra.ad F ↥𝔪₂ X.2 v.2 : ↥𝔪₂) : A)) =
    b (u.1 : A) ((LieAlgebra.ad F ↥𝔪₁ X.1 v.1 : ↥𝔪₁) : A) +
      b (u.2 : A) ((LieAlgebra.ad F ↥𝔪₂ X.2 v.2 : ↥𝔪₂) : A)
  simp only [map_add, LinearMap.add_apply, (horth _ u.1.2 _ (LieAlgebra.ad F ↥𝔪₂ X.2 v.2).2).1,
    (horth _ (LieAlgebra.ad F ↥𝔪₁ X.1 v.1).2 _ u.2.2).2, add_zero, zero_add]

/-- **The product chart**: for `Yᵢ ∈ 𝔪ᵢ` near `0`,
`e^{Y₁+Y₂} (X₁ + X₂) e^{-(Y₁+Y₂)} = e^{Y₁} X₁ e^{-Y₁} + e^{Y₂} X₂ e^{-Y₂}` (the summands commute,
so `e^{Y₁+Y₂} = e^{Y₁} e^{Y₂}`, `e^{Y₂}` fixes `X₁`, and `e^{Y₁}` fixes `e^{Y₂} X₂ e^{-Y₂} ∈ 𝔪₂`). -/
theorem exists_nhds_orbitMap_add :
    ∃ U ∈ 𝓝 (0 : A), ∀ X₁ ∈ 𝔪₁, ∀ X₂ ∈ 𝔪₂, ∀ Y₁ ∈ 𝔪₁, ∀ Y₂ ∈ 𝔪₂, Y₁ ∈ U → Y₂ ∈ U →
      orbitMap F (X₁ + X₂) (Y₁ + Y₂) = orbitMap F X₁ Y₁ + orbitMap F X₂ Y₂ := by
  letI := isTopologicalRing_of_moduleTopology F A
  obtain ⟨Ua, hUa, hadd⟩ := expA_add_of_commute F (A := A)
  obtain ⟨Ui, hUi, hinv⟩ := expA_mul_expA_neg F (A := A)
  obtain ⟨Um, hUm, hmem⟩ := exists_nhds_orbitMap_mem F (A := A)
  have hneg : (fun Y : A => -Y) ⁻¹' Ua ∈ 𝓝 (0 : A) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by rwa [neg_zero])
  refine ⟨Ua ∩ (fun Y : A => -Y) ⁻¹' Ua ∩ Ui ∩ Um,
    inter_mem (inter_mem (inter_mem hUa hneg) hUi) hUm, ?_⟩
  rintro X₁ hX₁ X₂ hX₂ Y₁ hY₁ Y₂ hY₂ ⟨⟨⟨ha₁, hn₁⟩, hi₁⟩, -⟩ ⟨⟨⟨ha₂, hn₂⟩, hi₂⟩, hm₂⟩
  have c₁₂ : Commute Y₁ Y₂ := h.commute₁₂ hY₁ hY₂
  have hZ₂ : orbitMap F X₂ Y₂ ∈ 𝔪₂ := hmem 𝔪₂ X₂ hX₂ Y₂ hY₂ hm₂
  have f₁ : expA F Y₂ * X₁ * expA F (-Y₂) = X₁ := by
    have hc : Commute X₁ (expA F Y₂) := commute_expA_of_commute (h.commute₁₂ hX₁ hY₂)
    rw [← hc.eq, mul_assoc, hinv Y₂ hi₂, mul_one]
  have f₂ : expA F Y₁ * (expA F Y₂ * X₂ * expA F (-Y₂)) * expA F (-Y₁) =
      expA F Y₂ * X₂ * expA F (-Y₂) := by
    have hc : Commute (orbitMap F X₂ Y₂) (expA F Y₁) :=
      commute_expA_of_commute (h.commute₁₂ hY₁ hZ₂).symm
    unfold orbitMap at hc
    rw [← hc.eq, mul_assoc, hinv Y₁ hi₁, mul_one]
  have ePlus : expA F (Y₁ + Y₂) = expA F Y₁ * expA F Y₂ := hadd Y₁ ha₁ Y₂ ha₂ c₁₂
  have eMinus : expA F (-(Y₁ + Y₂)) = expA F (-Y₂) * expA F (-Y₁) := by
    rw [neg_add_rev, hadd (-Y₂) hn₂ (-Y₁) hn₁ c₁₂.symm.neg_left.neg_right]
  unfold orbitMap
  rw [ePlus, eMinus]
  calc expA F Y₁ * expA F Y₂ * (X₁ + X₂) * (expA F (-Y₂) * expA F (-Y₁))
      = expA F Y₁ * (expA F Y₂ * X₁ * expA F (-Y₂)) * expA F (-Y₁) +
        expA F Y₁ * (expA F Y₂ * X₂ * expA F (-Y₂)) * expA F (-Y₁) := by
        simp only [mul_add, add_mul, mul_assoc]
    _ = expA F Y₁ * X₁ * expA F (-Y₁) + expA F Y₂ * X₂ * expA F (-Y₂) := by rw [f₁, f₂]

end IsIdealSum

end OrbitMeasure

end GSpinGGP
