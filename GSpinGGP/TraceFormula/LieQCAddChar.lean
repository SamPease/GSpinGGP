/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieQCScale
import GSpinGGP.Foundations.LocalFieldBridge
import TauCeti.NumberTheory.LocalField.AddChar.PontryaginDual

/-!
# Independence of Lie quasi-characters from the additive character `ψ`

Over a `p`-adic field `F`, any two nontrivial continuous unitary additive characters `ψ, ψ'`
differ by a nonzero scalar shift `ψ'(x) = ψ(a x)`, `a ∈ F^×`
(`NontrivialAddChar.exists_eq_mul`, via Tau Ceti's Pontryagin self-duality
`AddChar.exists_eq_mulShift_of_continuous`).

Replacing `ψ` by `ψ' = ψ(a ·)` replaces the pairing `(X, Y) ↦ ψ(b(X, Y))` by `(a • b, ψ)`,
hence:
* `selfDualMeasure B ψ' = selfDualMeasure (a • B) ψ` (`selfDualMeasure_eq_smul_of_addChar`);
* `IsOrbitMeasure G 𝔤 b ψ' O μ ↔ IsOrbitMeasure G 𝔤 (a • b) ψ O μ`
  (`isOrbitMeasure_iff_smul_of_addChar`);
* `ĵ_{b, ψ'}(O, X) = ĵ_{a • b, ψ}(O, X) = ĵ_{b, ψ}(a O, X)` on `𝔤_reg(F)` (`jHat_scale`,
  `jHat_eq_nilScale_of_addChar`).

Because `O ↦ a O` is a bijection on `Nil(𝔤_X)`, a local expansion of `θ` at `X` for `ψ`
transports to one for `ψ'` (`hasGermExpansionLie_of_addChar`), so the notion of Lie
quasi-character does not depend on `ψ` (`IsLieQuasiCharacter.of_addChar`, and
`GGPData.isLieQuasiCharacter_lieZero_of_addChar` on `𝔤⁰`).
-/

noncomputable section

open MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GSpinGGP

section AddCharShift

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- Over a `p`-adic field `F`, every nontrivial continuous additive character `ψ'` is a nonzero
scalar shift `x ↦ ψ (a * x)` of any other nontrivial continuous additive character `ψ`
(Tau Ceti `AddChar.exists_eq_mulShift_of_continuous`). -/
theorem NontrivialAddChar.exists_eq_mul (ψ ψ' : NontrivialAddChar F) :
    ∃ a : F, a ≠ 0 ∧ ∀ x : F, (ψ' x : ℂ) = ψ (a * x) := by
  letI := normValuativeRel F
  haveI := NormValuativeRel.isNonarchimedeanLocalField F
  obtain ⟨a, ha⟩ :=
    AddChar.exists_eq_mulShift_of_continuous ψ.continuous ψ.ne_one ψ'.continuous
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply ψ'.ne_one
    refine DFunLike.ext _ _ fun x => ?_
    simpa [AddChar.mulShift_apply] using DFunLike.congr_fun ha x
  refine ⟨a, ha0, fun x => ?_⟩
  have hx := DFunLike.congr_fun ha x
  rw [AddChar.mulShift_apply] at hx
  change ((ψ'.toAddChar x : Circle) : ℂ) = ((ψ.toAddChar (a * x) : Circle) : ℂ)
  rw [hx, mul_comm]

section SelfDual

variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]

theorem fourierWRT_eq_smul_of_addChar (μ : Measure V) (B : LinearMap.BilinForm F V)
    {ψ ψ' : NontrivialAddChar F} {a : F} (ha : ∀ x : F, (ψ' x : ℂ) = ψ (a * x))
    (f : V → ℂ) (Y : V) :
    fourierWRT μ B ψ' f Y = fourierWRT μ (a • B) ψ f Y := by
  unfold fourierWRT
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  dsimp only
  rw [ha (B X Y)]
  rfl

theorem isSelfDual_iff_smul_of_addChar (μ : Measure V) (B : LinearMap.BilinForm F V)
    {ψ ψ' : NontrivialAddChar F} {a : F} (ha : ∀ x : F, (ψ' x : ℂ) = ψ (a * x)) :
    IsSelfDual μ B ψ' ↔ IsSelfDual μ (a • B) ψ := by
  unfold IsSelfDual
  refine and_congr_right fun _ =>
    forall_congr' fun f => imp_congr_right fun _ => forall_congr' fun Z => ?_
  have hint :
      (∫ Y, fourierWRT μ B ψ' f Y * ψ' (-(B Z Y)) ∂μ) =
        ∫ Y, fourierWRT μ (a • B) ψ f Y * ψ (-((a • B) Z Y)) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    dsimp only
    rw [fourierWRT_eq_smul_of_addChar μ B ha f Y, ha (-(B Z Y)), mul_neg]
    rfl
  rw [hint]

theorem selfDualMeasure_eq_smul_of_addChar (B : LinearMap.BilinForm F V)
    {ψ ψ' : NontrivialAddChar F} {a : F} (ha : ∀ x : F, (ψ' x : ℂ) = ψ (a * x)) :
    selfDualMeasure B ψ' = selfDualMeasure (a • B) ψ := by
  have key := fun μ => isSelfDual_iff_smul_of_addChar μ B ha
  unfold selfDualMeasure
  by_cases h : ∃ μ, IsSelfDual μ B ψ'
  · have h' : ∃ μ, IsSelfDual μ (a • B) ψ := ⟨h.choose, (key _).mp h.choose_spec⟩
    rw [dite_eq_left h, dite_eq_left h']
    exact isSelfDual_unique ((key _).mp h.choose_spec) h'.choose_spec
  · have h' : ¬ ∃ μ, IsSelfDual μ (a • B) ψ := fun ⟨μ, hμ⟩ => h ⟨μ, (key μ).mpr hμ⟩
    rw [dite_eq_right h, dite_eq_right h']

end SelfDual

section JHatAddChar

variable {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A]
  [IsModuleTopology F A]
variable {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} {b : LinearMap.BilinForm F A}

theorem selfDualHaar_eq_smul_of_addChar {ψ ψ' : NontrivialAddChar F} {a : F}
    (ha : ∀ x : F, (ψ' x : ℂ) = ψ (a * x)) :
    selfDualHaar 𝔤 b ψ' = selfDualHaar 𝔤 (a • b) ψ := by
  haveI := isModuleTopology_lieSubalgebra 𝔤
  exact selfDualMeasure_eq_smul_of_addChar (restrictForm 𝔤 b) ha

theorem fourierLie_eq_smul_of_addChar {ψ ψ' : NontrivialAddChar F} {a : F}
    (ha : ∀ x : F, (ψ' x : ℂ) = ψ (a * x)) (f : ↥𝔤 → ℂ) (Y : ↥𝔤) :
    fourierLie 𝔤 b ψ' f Y = fourierLie 𝔤 (a • b) ψ f Y := by
  haveI := isModuleTopology_lieSubalgebra 𝔤
  unfold fourierLie
  rw [selfDualHaar_eq_smul_of_addChar ha]
  exact fourierWRT_eq_smul_of_addChar _ (restrictForm 𝔤 b) ha f Y

theorem isOrbitMeasure_iff_smul_of_addChar {ψ ψ' : NontrivialAddChar F} {a : F}
    (ha : ∀ x : F, (ψ' x : ℂ) = ψ (a * x)) (O : NilOrbit G 𝔤) (μ : Measure ↥𝔤) :
    IsOrbitMeasure G 𝔤 b ψ' O μ ↔ IsOrbitMeasure G 𝔤 (a • b) ψ O μ := by
  haveI := t2Space_of_moduleTopology F A
  haveI := isModuleTopology_lieSubalgebra 𝔤
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔤
  unfold IsOrbitMeasure
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun X => imp_congr_right fun _ => forall_congr' fun C =>
      imp_congr_right fun _ => exists_congr fun U => and_congr_right fun _ =>
        forall_congr' fun S => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  haveI : IsModuleTopology F ↥C := isModuleTopologyOfFiniteDimensional (𝕜 := F)
  have hsd := selfDualMeasure_eq_smul_of_addChar
    ((kirillovForm 𝔤 b X).compl₁₂ C.subtype C.subtype) ha
  have hform : a • (kirillovForm 𝔤 b X).compl₁₂ C.subtype C.subtype =
      (kirillovForm 𝔤 (a • b) X).compl₁₂ C.subtype C.subtype := rfl
  rw [hsd, hform]

theorem orbitMeasure_eq_smul_of_addChar {ψ ψ' : NontrivialAddChar F} {a : F} (ha0 : a ≠ 0)
    (ha : ∀ x : F, (ψ' x : ℂ) = ψ (a * x))
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤)
    (hu : ∀ O' μ ν, IsOrbitMeasure G 𝔤 b ψ O' μ → IsOrbitMeasure G 𝔤 b ψ O' ν → μ = ν)
    (O : NilOrbit G 𝔤) :
    orbitMeasure G 𝔤 b ψ' O = orbitMeasure G 𝔤 (a • b) ψ O := by
  have key := isOrbitMeasure_iff_smul_of_addChar (G := G) (𝔤 := 𝔤) (b := b) ha O
  obtain ⟨k, hk⟩ := exists_finrank_add_eq_of_mem_nilOrbitSet hG O
  have hu' := isOrbitMeasure_unique_smul (G := G) (𝔤 := 𝔤) (b := b) ψ ha0 O (hu O) k hk
  unfold orbitMeasure
  by_cases h : ∃ μ, IsOrbitMeasure G 𝔤 b ψ' O μ
  · have h' : ∃ μ, IsOrbitMeasure G 𝔤 (a • b) ψ O μ := ⟨h.choose, (key _).mp h.choose_spec⟩
    rw [dite_eq_left h, dite_eq_left h']
    exact hu' _ _ ((key _).mp h.choose_spec) h'.choose_spec
  · have h' : ¬ ∃ μ, IsOrbitMeasure G 𝔤 (a • b) ψ O μ := fun ⟨μ, hμ⟩ => h ⟨μ, (key μ).mpr hμ⟩
    rw [dite_eq_right h, dite_eq_right h']

theorem isJHat_iff_smul_of_addChar {ψ ψ' : NontrivialAddChar F} {a : F} (ha0 : a ≠ 0)
    (ha : ∀ x : F, (ψ' x : ℂ) = ψ (a * x))
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤)
    (hu : ∀ O' μ ν, IsOrbitMeasure G 𝔤 b ψ O' μ → IsOrbitMeasure G 𝔤 b ψ O' ν → μ = ν)
    (O : NilOrbit G 𝔤) (j : ↥𝔤 → ℂ) :
    IsJHat G 𝔤 b ψ' O j ↔ IsJHat G 𝔤 (a • b) ψ O j := by
  unfold IsJHat
  rw [selfDualHaar_eq_smul_of_addChar ha, orbitMeasure_eq_smul_of_addChar ha0 ha hG hu O]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun f => imp_congr_right fun _ => ?_
  simp_rw [fourierLie_eq_smul_of_addChar ha]

/-- **Changing `ψ` to `ψ'(x) = ψ(a x)` permutes `ĵ(O, ·)` by `O ↦ a O`**:
`ĵ_{b, ψ'}(O, X) = ĵ_{b, ψ}(a O, X)` for regular semisimple `X ∈ 𝔤`. -/
theorem jHat_eq_nilScale_of_addChar (ψ ψ' : NontrivialAddChar F) {a : F} (ha0 : a ≠ 0)
    (ha : ∀ x : F, (ψ' x : ℂ) = ψ (a * x))
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤)
    (hnd : (restrictForm 𝔤 b).Nondegenerate)
    (hopen : IsOpen {Z : ↥𝔤 | IsRegularSS 𝔤 (Z : A)})
    (hu : ∀ O' μ ν, IsOrbitMeasure G 𝔤 b ψ O' μ → IsOrbitMeasure G 𝔤 b ψ O' ν → μ = ν)
    (O : NilOrbit G 𝔤) (X : A) (hX : X ∈ 𝔤) (hXr : IsRegularSS 𝔤 X) :
    jHat G 𝔤 b ψ' O X =
      jHat G 𝔤 b ψ (nilScale (algebraMap F A a) (Algebra.commutes a)
        (algebraMap_mul_mem a) O) X := by
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔤
  haveI := t2Space_of_moduleTopology F A
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔤
  let u : Aˣ := Units.map (algebraMap F A).toMonoidHom (Units.mk0 a ha0)
  have hu1 : (u : A) = algebraMap F A a := rfl
  have hu2 : ((u⁻¹ : Aˣ) : A) = algebraMap F A a⁻¹ := rfl
  have hform : scaleForm b (u : A) = a • b := LinearMap.ext₂ fun Y Z => by
    rw [scaleForm_apply, hu1, ← Algebra.smul_def, map_smul, LinearMap.smul_apply]
    rfl
  have hnd' : (restrictForm 𝔤 (a • b)).Nondegenerate :=
    hform ▸ restrictForm_scaleForm_nondegenerate u
      (fun Y hY => by rw [hu1, ← Algebra.smul_def]; exact 𝔤.smul_mem a hY)
      (fun Y hY => by rw [hu2, ← Algebra.smul_def]; exact 𝔤.smul_mem a⁻¹ hY) hnd
  have hstep1 : jHat G 𝔤 b ψ' O X = jHat G 𝔤 (a • b) ψ O X := by
    have key := isJHat_iff_smul_of_addChar (G := G) (𝔤 := 𝔤) (b := b) ha0 ha hG hu O
    unfold jHat
    by_cases h : ∃ j, IsJHat G 𝔤 b ψ' O j
    · have h' : ∃ j, IsJHat G 𝔤 (a • b) ψ O j := ⟨h.choose, (key _).mp h.choose_spec⟩
      simp only [h, h', hX, ↓reduceDIte]
      have hμ := isSelfDual_selfDualHaar_of_nondegenerate 𝔤 hnd' ψ
      haveI := hμ.1
      exact eqOn_of_isJHat hμ ((key _).mp h.choose_spec) h'.choose_spec hopen le_rfl
        (show (⟨X, hX⟩ : ↥𝔤) ∈ {Z : ↥𝔤 | IsRegularSS 𝔤 (Z : A)} from hXr)
    · have h' : ¬ ∃ j, IsJHat G 𝔤 (a • b) ψ O j := fun ⟨j, hj⟩ => h ⟨j, (key j).mpr hj⟩
      simp only [h, h', ↓reduceDIte]
  rw [hstep1, ← hform]
  exact jHat_scale (G := G) ψ u (fun x => Algebra.commutes a x)
    (fun Y hY => by rw [hu1, ← Algebra.smul_def]; exact 𝔤.smul_mem a hY)
    (fun Y hY => by rw [hu2, ← Algebra.smul_def]; exact 𝔤.smul_mem a⁻¹ hY)
    (fun Y Z => by rw [hu1, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul,
      LinearMap.smul_apply])
    hnd hopen hu O X hX hXr

/-- **Local expansions are independent of `ψ`**: if `θ` has a local expansion at `D` for `ψ`,
then it has one at `D` for every `ψ'` (with coefficients permuted by `O ↦ a O`, where
`ψ'(x) = ψ(a x)`). -/
theorem hasGermExpansionLie_of_addChar (ψ ψ' : NontrivialAddChar F)
    {θ : ↥𝔤 → ℂ} {D : A}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤)
    (hnd : (restrictForm (lieCentralizer 𝔤 D) b).Nondegenerate)
    (hopen : IsOpen {Z : ↥(lieCentralizer 𝔤 D) | IsRegularSS (lieCentralizer 𝔤 D) (Z : A)})
    (hu : ∀ O' μ ν,
      IsOrbitMeasure (lieGrpCentralizer G D) (lieCentralizer 𝔤 D) b ψ O' μ →
      IsOrbitMeasure (lieGrpCentralizer G D) (lieCentralizer 𝔤 D) b ψ O' ν → μ = ν)
    {c : NilOrbit (lieGrpCentralizer G D) (lieCentralizer 𝔤 D) → ℂ}
    (hc : HasGermExpansionLie G 𝔤 b ψ θ D c) :
    ∃ c', HasGermExpansionLie G 𝔤 b ψ' θ D c' := by
  obtain ⟨a, ha0, ha⟩ := NontrivialAddChar.exists_eq_mul ψ ψ'
  let u : Aˣ := Units.map (algebraMap F A).toMonoidHom (Units.mk0 a ha0)
  let Φ : NilOrbit (lieGrpCentralizer G D) (lieCentralizer 𝔤 D) ≃
      NilOrbit (lieGrpCentralizer G D) (lieCentralizer 𝔤 D) :=
    nilScaleEquiv u (fun x => Algebra.commutes a x)
      (algebraMap_mul_mem a) (algebraMap_mul_mem a⁻¹)
  have hGD := conj_mem_lieCentralizer_of_mem_lieGrpCentralizer hG D
  obtain ⟨hfin, ω, hω, hexp⟩ := hc
  refine ⟨c ∘ Φ, (hfin.preimage Φ.injective.injOn).subset fun _ h => h, ω, hω,
    fun Y hYω hY hYr Z hZ => ?_⟩
  rw [hexp Y hYω hY hYr Z hZ, ← finsum_comp_equiv Φ]
  refine finsum_congr fun O => ?_
  rw [Function.comp_apply, jHat_eq_nilScale_of_addChar ψ ψ' ha0 ha hGD hnd hopen hu O Y hY hYr]
  rfl

/-- **Lie quasi-characters are independent of `ψ`** (for any `(G, 𝔤, b)` satisfying the hypotheses
of `jHat_scale` on every semisimple centralizer). -/
theorem IsLieQuasiCharacter.of_addChar (ψ ψ' : NontrivialAddChar F)
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤)
    (hnd : ∀ D ∈ 𝔤, IsSS F D → (restrictForm (lieCentralizer 𝔤 D) b).Nondegenerate)
    (hopen : ∀ D ∈ 𝔤, IsSS F D →
      IsOpen {Z : ↥(lieCentralizer 𝔤 D) | IsRegularSS (lieCentralizer 𝔤 D) (Z : A)})
    (hu : ∀ D ∈ 𝔤, IsSS F D → ∀ O' μ ν,
      IsOrbitMeasure (lieGrpCentralizer G D) (lieCentralizer 𝔤 D) b ψ O' μ →
      IsOrbitMeasure (lieGrpCentralizer G D) (lieCentralizer 𝔤 D) b ψ O' ν → μ = ν)
    {θ : ↥𝔤 → ℂ} (hθ : IsLieQuasiCharacter G 𝔤 b ψ θ) :
    IsLieQuasiCharacter G 𝔤 b ψ' θ :=
  ⟨hθ.1, fun X hX =>
    let ⟨_, hc⟩ := hθ.2 X hX
    hasGermExpansionLie_of_addChar ψ ψ' hG (hnd X X.property hX) (hopen X X.property hX)
      (hu X X.property hX) hc⟩

end JHatAddChar

end AddCharShift

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **Lie quasi-characters on `𝔤⁰(F)` do not depend on `ψ`**: if `θ` is a quasi-character on
`𝔤⁰(F)` for one nontrivial additive character `ψ`, it is a quasi-character for every `ψ'`. -/
theorem isLieQuasiCharacter_lieZero_of_addChar (d : GGPData F) (ψ ψ' : NontrivialAddChar F)
    {θ : ↥d.lieZero → ℂ} (hθ : IsLieQuasiCharacter d.G d.lieZero d.bilin ψ θ) :
    IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ :=
  hθ.of_addChar ψ ψ' (fun g hg _ hY => d.conj_mem_lie0 ⟨g, hg⟩ hY)
    (fun _ hD hss => d.restrictForm_lieCentralizer_lieZero_nondegenerate hD hss)
    (fun _ hD hss => d.isOpen_setOf_isRegularSS_lieCentralizer_lieZero hD hss)
    (fun _ hD hss => d.isOrbitMeasure_unique_lieZero ψ hD hss)

end GGPData

end GSpinGGP
