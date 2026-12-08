/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.JHatLieZeroExists
import GSpinGGP.TraceFormula.LieZeroFactors
import GSpinGGP.TraceFormula.OrbitMeasureProd

/-!
# Orbit charts and orbit measures on the factors of `𝔤⁰`

For the factors `𝔪_even`, `𝔪_odd` of `𝔤⁰ = so(W) ⊕ so(V)` (`GGPData.lieEven`, `GGPData.lieOdd`):

* `GGPData.eventually_conj_eq_orbitMap_lieZero`, `GGPData.eventually_conj_eq_orbitMap_lieOdd`,
  `GGPData.eventually_conj_eq_orbitMap_lieEven`: local surjectivity of the orbit charts
  `Y ↦ e^Y X e^{-Y}` on `𝔤⁰` and on the factors, from that on `𝔤 = 𝔷 ⊕ 𝔤⁰`
  (`eventually_conj_eq_orbitMap`) and `eventually_conj_eq_orbitMap_of_commute_in`;
* `GGPData.exists_isOrbitMeasure_lieOdd`, `GGPData.exists_isOrbitMeasure_lieEven`: every
  nilpotent `G(F)`-orbit of a factor carries an orbit measure. A nilpotent orbit of `𝔪_odd` is a
  nilpotent orbit of `𝔤⁰` (`exists_nilOrbit_image_val_eq_of_le`), whose orbit measure exists
  (`GGPData.exists_isOrbitMeasure_isJHat_lieGrpCentralizer_lieZero`); `𝔪_even` commutes with
  `𝔪_odd`, so its restriction to `𝔪_odd` is an orbit measure there
  (`isOrbitMeasure_comap_of_commute_in`);
* `GGPData.isOrbitMeasure_lieZero_eq_map_prod`: the orbit measure of `O₁ + O₂ ⊆ 𝔤⁰` is the image
  of the product of the orbit measures of `O₁ ⊆ 𝔪_even` and `O₂ ⊆ 𝔪_odd`
  (`IsIdealSum.isOrbitMeasure_eq_map_prod`; the factors annihilate each other, so the trace form
  makes them orthogonal); `GGPData.isOrbitMeasure_lieCentralizer_zero_eq_map_prod`: the same for
  `Z_G(0)` acting on `𝔤⁰_0`.
-/

noncomputable section

open MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **The orbit charts of `𝔤⁰` are locally onto**: for `X ∈ 𝔤⁰`, a complement `C` of `𝔤⁰_X` and
a neighbourhood `U` of `0`, every `k ∈ G(F)` near `1` has `k X k⁻¹ = e^Y X e^{-Y}` with `Y ∈ C ∩ U`
(from `𝔤 = 𝔷 ⊕ 𝔤⁰`, `eventually_conj_eq_orbitMap`). -/
theorem eventually_conj_eq_orbitMap_lieZero (X : ↥d.lieZero) (C : Submodule F ↥d.lieZero)
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥d.lieZero X))) {U : Set d.ambient}
    (hU : U ∈ 𝓝 (0 : d.ambient)) :
    ∀ᶠ k : ↥d.G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥d.lieZero) : d.ambient) ∈ U ∧
      ((k : d.ambientˣ) : d.ambient) * (X : d.ambient) *
          (((k : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
        orbitMap F (X : d.ambient) ((Y : ↥d.lieZero) : d.ambient) := by
  have hexpG : ∀ᶠ Y in 𝓝 (0 : d.ambient), Y ∈ d.lie →
      ∃ g ∈ d.G, (g : d.ambient) = expA F Y := by
    filter_upwards [eventually_expA_mem_G d] with Y hY hYl
    obtain ⟨g, hg⟩ := hY hYl
    exact ⟨g, g.2, hg⟩
  have hlogG : ∀ᶠ Y in 𝓝 (0 : d.ambient), ∀ g ∈ d.G,
      (g : d.ambient) = expA F Y → Y ∈ d.lie := by
    filter_upwards [eventually_mem_lie_of_expA_mem d] with Y hY g hg hgY
    exact hY ⟨g, hg⟩ hgY
  have hs : ∀ X : ↥d.lie, ∀ C : Submodule F ↥d.lie,
      IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥d.lie X)) → ∀ U ∈ 𝓝 (0 : d.ambient),
      ∀ᶠ k : ↥d.G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥d.lie) : d.ambient) ∈ U ∧
        ((k : d.ambientˣ) : d.ambient) * (X : d.ambient) *
            (((k : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
          orbitMap F (X : d.ambient) ((Y : ↥d.lie) : d.ambient) :=
    fun X C hC U hU => eventually_conj_eq_orbitMap F hexpG hlogG X C hC hU
  exact eventually_conj_eq_orbitMap_of_commute_in (G := d.G) (𝔥 := d.lie) (𝔪 := d.lieZero)
    (𝔷 := d.lieCenter) d.lie_eq_center_sup_lie0
    (fun Z hZ a _ => d.commute_of_mem_lieCenter hZ a) d.lieZero_le_lie hs X C hC hU

/-- Local surjectivity of the orbit charts on the odd factor `𝔪_odd` (it commutes with
`𝔪_even`, `eventually_conj_eq_orbitMap_of_commute_in`). -/
theorem eventually_conj_eq_orbitMap_lieOdd (X : ↥d.lieOdd) (C : Submodule F ↥d.lieOdd)
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥d.lieOdd X))) {U : Set d.ambient}
    (hU : U ∈ 𝓝 (0 : d.ambient)) :
    ∀ᶠ k : ↥d.G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥d.lieOdd) : d.ambient) ∈ U ∧
      ((k : d.ambientˣ) : d.ambient) * (X : d.ambient) *
          (((k : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
        orbitMap F (X : d.ambient) ((Y : ↥d.lieOdd) : d.ambient) :=
  have h := d.isIdealSum_lieEven_lieOdd
  eventually_conj_eq_orbitMap_of_commute_in h.sum (fun _ hZ _ ha => h.commute₁₂ hZ ha) h.le₂
    d.eventually_conj_eq_orbitMap_lieZero X C hC hU

/-- Local surjectivity of the orbit charts on the even factor `𝔪_even`. -/
theorem eventually_conj_eq_orbitMap_lieEven (X : ↥d.lieEven) (C : Submodule F ↥d.lieEven)
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥d.lieEven X))) {U : Set d.ambient}
    (hU : U ∈ 𝓝 (0 : d.ambient)) :
    ∀ᶠ k : ↥d.G in 𝓝 1, ∃ Y : ↥C, ((Y : ↥d.lieEven) : d.ambient) ∈ U ∧
      ((k : d.ambientˣ) : d.ambient) * (X : d.ambient) *
          (((k : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
        orbitMap F (X : d.ambient) ((Y : ↥d.lieEven) : d.ambient) :=
  have h := d.isIdealSum_lieEven_lieOdd.symm
  eventually_conj_eq_orbitMap_of_commute_in h.sum (fun _ hZ _ ha => h.commute₁₂ hZ ha) h.le₂
    d.eventually_conj_eq_orbitMap_lieZero X C hC hU

/-- **Orbit measures exist on the odd factor**: every nilpotent `G(F)`-orbit `O` of `𝔪_odd` is a
nilpotent orbit of `𝔤⁰`, which carries an orbit measure
(`exists_isOrbitMeasure_isJHat_lieGrpCentralizer_lieZero`); its restriction to `𝔪_odd` is an
orbit measure of `O` (`isOrbitMeasure_comap_of_commute_in`, `𝔪_even` commutes with `𝔪_odd`). -/
theorem exists_isOrbitMeasure_lieOdd (ψ : NontrivialAddChar F) (O : NilOrbit d.G d.lieOdd) :
    ∃ μ, IsOrbitMeasure d.G d.lieOdd d.bilin ψ O μ := by
  have key : ∀ O : NilOrbit (lieGrpCentralizer d.G 0) d.lieOdd,
      ∃ μ, IsOrbitMeasure (lieGrpCentralizer d.G 0) d.lieOdd d.bilin ψ O μ := by
    intro O
    have h := d.isIdealSum_lieEven_lieOdd_zero
    obtain ⟨O', hO'⟩ := exists_nilOrbit_image_val_eq_of_le h.le₂ h.conj₂ O
    obtain ⟨⟨μ, hμ⟩, -⟩ :=
      d.exists_isOrbitMeasure_isJHat_lieGrpCentralizer_lieZero ψ (zero_mem _) (isSS_zero F) O'
    exact ⟨_, isOrbitMeasure_comap_of_commute_in ψ h.sum
      (fun _ hZ _ ha => h.commute₁₂ hZ ha) h.le₂ hO' hμ⟩
  rw [lieGrpCentralizer_zero_eq] at key
  exact key O

/-- **Orbit measures exist on the even factor** (as `exists_isOrbitMeasure_lieOdd`). -/
theorem exists_isOrbitMeasure_lieEven (ψ : NontrivialAddChar F) (O : NilOrbit d.G d.lieEven) :
    ∃ μ, IsOrbitMeasure d.G d.lieEven d.bilin ψ O μ := by
  have key : ∀ O : NilOrbit (lieGrpCentralizer d.G 0) d.lieEven,
      ∃ μ, IsOrbitMeasure (lieGrpCentralizer d.G 0) d.lieEven d.bilin ψ O μ := by
    intro O
    have h := d.isIdealSum_lieEven_lieOdd_zero.symm
    obtain ⟨O', hO'⟩ := exists_nilOrbit_image_val_eq_of_le h.le₂ h.conj₂ O
    obtain ⟨⟨μ, hμ⟩, -⟩ :=
      d.exists_isOrbitMeasure_isJHat_lieGrpCentralizer_lieZero ψ (zero_mem _) (isSS_zero F) O'
    exact ⟨_, isOrbitMeasure_comap_of_commute_in ψ h.sum
      (fun _ hZ _ ha => h.commute₁₂ hZ ha) h.le₂ hO' hμ⟩
  rw [lieGrpCentralizer_zero_eq] at key
  exact key O


/-- `so(W) × 0` and `0 × so(V)` annihilate each other in `C(W) × C(V)`. -/
theorem mul_eq_zero_of_mem_lieSoW_of_mem_lieSoV {a c : d.ambient} (ha : a ∈ d.lieSoW)
    (hc : c ∈ d.lieSoV) : a * c = 0 ∧ c * a = 0 :=
  ⟨Prod.ext (by simp [hc.1]) (by simp [ha.2]), Prod.ext (by simp [hc.1]) (by simp [ha.2])⟩

/-- The trace form makes the two factors of `𝔤⁰` orthogonal. -/
theorem bilin_eq_zero_of_mem_lieEven_of_mem_lieOdd {a c : d.ambient} (ha : a ∈ d.lieEven)
    (hc : c ∈ d.lieOdd) : d.bilin a c = 0 ∧ d.bilin c a = 0 := by
  have key : a * c = 0 ∧ c * a = 0 := by
    by_cases hm : Odd d.m
    · rw [d.lieEven_of_odd hm] at ha
      rw [d.lieOdd_of_odd hm] at hc
      exact (d.mul_eq_zero_of_mem_lieSoW_of_mem_lieSoV hc ha).symm
    · rw [d.lieEven_of_not_odd hm] at ha
      rw [d.lieOdd_of_not_odd hm] at hc
      exact d.mul_eq_zero_of_mem_lieSoW_of_mem_lieSoV ha hc
  simp [GGPData.bilin_apply, key.1, key.2]

/-- **Orbit measures of `𝔤⁰` are products** (Thesis §5.2): the orbit measure of
`O₁ + O₂ ⊆ 𝔤⁰ = 𝔪_even ⊕ 𝔪_odd` is the image under `(Y₁, Y₂) ↦ Y₁ + Y₂` of the product of the orbit
measures of `O₁ ⊆ 𝔪_even` and `O₂ ⊆ 𝔪_odd`. -/
theorem isOrbitMeasure_lieZero_eq_map_prod (ψ : NontrivialAddChar F)
    {O₁ : NilOrbit d.G d.lieEven} {O₂ : NilOrbit d.G d.lieOdd} {μ : Measure ↥d.lieZero}
    {μ₁ : Measure ↥d.lieEven} {μ₂ : Measure ↥d.lieOdd}
    (hμ : IsOrbitMeasure d.G d.lieZero d.bilin ψ
      (d.isIdealSum_lieEven_lieOdd.nilOrbitEquiv (O₁, O₂)) μ)
    (hμ₁ : IsOrbitMeasure d.G d.lieEven d.bilin ψ O₁ μ₁)
    (hμ₂ : IsOrbitMeasure d.G d.lieOdd d.bilin ψ O₂ μ₂) :
    μ = (μ₁.prod μ₂).map d.isIdealSum_lieEven_lieOdd.sumEquiv :=
  d.isIdealSum_lieEven_lieOdd.isOrbitMeasure_eq_map_prod
    (fun _ ha _ hc => d.bilin_eq_zero_of_mem_lieEven_of_mem_lieOdd ha hc) d.bilin_lie_invariant
    d.restrictForm_lieZero_nondegenerate
    (fun X C hC _ hU => d.eventually_conj_eq_orbitMap_lieZero X C hC hU) hμ hμ₁ hμ₂

/-- `isOrbitMeasure_lieZero_eq_map_prod` for `Z_G(0)` acting on `𝔤⁰_0 = 𝔪_even ⊕ 𝔪_odd`
(`isIdealSum_lieEven_lieOdd_zero`), the form in which the descent to `X = 0` meets it. -/
theorem isOrbitMeasure_lieCentralizer_zero_eq_map_prod (ψ : NontrivialAddChar F)
    {O₁ : NilOrbit (lieGrpCentralizer d.G 0) d.lieEven}
    {O₂ : NilOrbit (lieGrpCentralizer d.G 0) d.lieOdd} {μ : Measure ↥(lieCentralizer d.lieZero 0)}
    {μ₁ : Measure ↥d.lieEven} {μ₂ : Measure ↥d.lieOdd}
    (hμ : IsOrbitMeasure (lieGrpCentralizer d.G 0) (lieCentralizer d.lieZero 0) d.bilin ψ
      (d.isIdealSum_lieEven_lieOdd_zero.nilOrbitEquiv (O₁, O₂)) μ)
    (hμ₁ : IsOrbitMeasure (lieGrpCentralizer d.G 0) d.lieEven d.bilin ψ O₁ μ₁)
    (hμ₂ : IsOrbitMeasure (lieGrpCentralizer d.G 0) d.lieOdd d.bilin ψ O₂ μ₂) :
    μ = (μ₁.prod μ₂).map d.isIdealSum_lieEven_lieOdd_zero.sumEquiv := by
  have key : ∀ (G' : Subgroup d.ambientˣ) (𝔥 : LieSubalgebra F d.ambient), G' = d.G →
      𝔥 = d.lieZero → (restrictForm 𝔥 d.bilin).Nondegenerate ∧
      ∀ X : ↥𝔥, ∀ C : Submodule F ↥𝔥,
        IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥𝔥 X)) → ∀ U ∈ 𝓝 (0 : d.ambient),
        ∀ᶠ k : ↥G' in 𝓝 1, ∃ Y : ↥C, ((Y : ↥𝔥) : d.ambient) ∈ U ∧
          ((k : d.ambientˣ) : d.ambient) * (X : d.ambient) *
            (((k : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
              orbitMap F (X : d.ambient) ((Y : ↥𝔥) : d.ambient) := by
    rintro _ _ rfl rfl
    exact ⟨d.restrictForm_lieZero_nondegenerate,
      fun X C hC _ hU => d.eventually_conj_eq_orbitMap_lieZero X C hC hU⟩
  obtain ⟨hnd, hsurj⟩ := key _ _ (lieGrpCentralizer_zero_eq _) (lieCentralizer_zero _)
  exact d.isIdealSum_lieEven_lieOdd_zero.isOrbitMeasure_eq_map_prod
    (fun _ ha _ hc => d.bilin_eq_zero_of_mem_lieEven_of_mem_lieOdd ha hc) d.bilin_lie_invariant
    hnd hsurj hμ hμ₁ hμ₂

end GGPData

end GSpinGGP
