/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.JHatLieZeroExists
import GSpinGGP.TraceFormula.AGExpChart
import GSpinGGP.TraceFormula.LiftLie
import GSpinGGP.TraceFormula.GermTranslate
import GSpinGGP.TraceFormula.RegularSetAG

/-!
# Transfer of Lie quasi-characters to `G(F)` near `1`

For a small descent neighbourhood `ω` of `0` in `𝔤⁰(F)` (`exp : ω ≃ Ω₀`), a Lie quasi-character
`θ'` on `𝔤⁰(F)` vanishing off `ω` transfers to a quasi-character `Θ ∈ QC(G(F), χ⁻¹)` vanishing
off `A_G(F)·Ω₀` via `Θ(a e^X) = χ(a)⁻¹ θ'(X)` (Thesis Prop 12.1.1(i), (12.1.12)–(12.1.13);
BP Astérisque 418, Prop 11.2.1, §11.2 p. 244).

* `exists_nhds_isSS_of_isSS_expA`, `exists_nhds_isSS_of_isSS_expA_conj`: near `0`, `X ∈ F[e^X]`,
  so semisimplicity of `e^X` forces semisimplicity of `X`.
* `GGPData.exists_nhds_isRegularSS_lieZero_of_expA_conj`: for `X ∈ 𝔤⁰(F)` conjugate to a small
  element, `e^X ∈ G_reg(F)` forces `X ∈ 𝔤⁰_reg(F)`.
* `GGPData.exists_nhds_forall_hasGermExpansion_of_lie_exp`: converse of `LieGermLift` over all
  nilpotent orbits (using `exists_isOrbitMeasure_isJHat_lieGrpCentralizer_lieZero`): a local
  expansion of `θ'` at semisimple `X ∈ ω` gives one of `θ` at `y = e^X`, uniformly in `ψ`.
-/

noncomputable section

open MeasureTheory Filter Topology

open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

section General

variable (F : Type*) [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A] [IsModuleTopology F A]

/-- Near `0`, if `e^X` is semisimple then `X` is semisimple (`X ∈ F[e^X]` by
`exists_nhds_mem_of_expA_mem`). -/
theorem exists_nhds_isSS_of_isSS_expA :
    ∃ U ∈ 𝓝 (0 : A), ∀ X ∈ U, IsSS F (expA F X) → IsSS F X := by
  obtain ⟨U, hU, h⟩ := exists_nhds_mem_of_expA_mem F (A := A)
  exact ⟨U, hU, fun X hX hss => isSS_of_mem_adjoin hss
    (h X hX (Algebra.adjoin F {expA F X}) (Algebra.self_mem_adjoin_singleton F _))⟩

/-- For `X` conjugate to a small element, semisimplicity of `e^X` implies semisimplicity of `X`
(`exists_nhds_isSS_of_isSS_expA`, transported by `expA_units_conj`). -/
theorem exists_nhds_isSS_of_isSS_expA_conj :
    ∃ U ∈ 𝓝 (0 : A), ∀ (u : Aˣ) (Y : A), Y ∈ U →
      IsSS F (expA F ((u : A) * Y * ((u⁻¹ : Aˣ) : A))) →
        IsSS F ((u : A) * Y * ((u⁻¹ : Aˣ) : A)) := by
  obtain ⟨U, hU, h⟩ := exists_nhds_isSS_of_isSS_expA F (A := A)
  refine ⟨U, hU, fun u Y hY hss => ?_⟩
  rw [expA_units_conj] at hss
  exact (isSS_units_conj u Y).mpr (h Y hY ((isSS_units_conj u (expA F Y)).mp hss))

variable {F}

/-- A function vanishing off a closed set `Ω ⊆ G(F)` has the zero local expansion at every
`x ∉ Ω` (`eventually_mul_expA_mem`). -/
theorem hasGermExpansion_zero_of_notMem_isClosed {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {Ω : Set ↥G} (hΩ : IsClosed Ω)
    {θ : ↥G → ℂ} (hθ : ∀ g : ↥G, g ∉ Ω → θ g = 0) {x : ↥G} (hx : x ∉ Ω) :
    HasGermExpansion G 𝔤 b ψ θ x 0 := by
  refine ⟨by simp, ?_⟩
  obtain ⟨U, hU, hmem⟩ := (eventually_mul_expA_mem F (hΩ.isOpen_compl.mem_nhds hx)).exists_mem
  refine ⟨U, hU, fun X hX _ _ y hy => ?_⟩
  rw [hθ y (hmem X hX y hy)]
  simp

end General

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F)

/-- For `X ∈ 𝔤⁰(F)` conjugate to a small element, `e^X ∈ G_reg(F)` implies `X ∈ 𝔤⁰_reg(F)`:
semisimplicity by `exists_nhds_isSS_of_isSS_expA_conj`, and abelianness of `𝔤⁰_X ≤ 𝔤_X = 𝔤_{e^X}`
by `exists_nhds_commute_expA_conj_iff`. -/
theorem exists_nhds_isRegularSS_lieZero_of_expA_conj :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (X : ↥d.lieZero),
      (∃ (g : ↥d.G) (X₁ : d.ambient), X₁ ∈ ω₀ ∧
        (X : d.ambient) = ((g : d.ambientˣ) : d.ambient) * X₁ * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      ∀ y : ↥d.G, ((y : d.ambientˣ) : d.ambient) = expA F (X : d.ambient) →
        y ∈ regularSet d.G d.lie → IsRegularSS d.lieZero (X : d.ambient) := by
  obtain ⟨Uc, hUc, hcomm⟩ := exists_nhds_commute_expA_conj_iff F (A := d.ambient)
  obtain ⟨Us, hUs, hss⟩ := exists_nhds_isSS_of_isSS_expA_conj F (A := d.ambient)
  refine ⟨Uc ∩ Us, inter_mem hUc hUs, fun X ⟨g, X₁, hX₁, hXg⟩ y hy hyreg => ?_⟩
  set u : d.ambientˣ := (g : d.ambientˣ)
  have hXu : (X : d.ambient) = (u : d.ambient) * X₁ * ((u⁻¹ : d.ambientˣ) : d.ambient) := hXg
  have hXss : IsSS F (X : d.ambient) := by
    have hyss : IsSS F (expA F ((u : d.ambient) * X₁ * ((u⁻¹ : d.ambientˣ) : d.ambient))) := by
      rw [← hXu, ← hy]
      exact hyreg.1
    rw [hXu]
    exact hss u X₁ hX₁.2 hyss
  have hyX : ∀ W : d.ambient, Commute W ((y : d.ambientˣ) : d.ambient) ↔
      Commute W (X : d.ambient) :=
    fun W => by rw [hy, hXu]; exact hcomm u X₁ hX₁.1 W
  have hle : lieCentralizer d.lieZero (X : d.ambient) ≤
      lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient) := by
    rw [lieCentralizer_eq_of_commute_iff hyX]
    intro W hW
    obtain ⟨hW0, hWX⟩ := mem_lieCentralizer.mp hW
    exact mem_lieCentralizer.mpr ⟨d.lieZero_le_lie hW0, hWX⟩
  exact ⟨hXss, isLieAbelian_of_le hle hyreg.2⟩

/-- **Local expansions of `θ` at `y = e^X` from local expansions of `θ'` at `X ∈ ω`** (converse of
`LieGermLift.exists_nhds_forall_hasGermExpansionLie_liftLie`; Thesis Prop 12.1.1, BP Astérisque 418,
Prop 11.2.1 and §4.4–4.6).  There is a neighbourhood `ω₀` of `0` (independent of `ψ`) such that if
`ω ⊆ 𝔤⁰(F)` is open and conjugation-small for `ω₀`, `θ` is `χ`-equivariant on `e^{ω ∩ 𝔤⁰_reg}` and
agrees with `θ'` there, then a local expansion of `θ'` at a semisimple `X ∈ ω` transports to a local
expansion of `θ` at `y = e^X`.

Every nilpotent orbit `O'` of `(Z_G(X), 𝔤⁰_X)` carries an orbit measure and `ĵ`
(`exists_isOrbitMeasure_isJHat_lieGrpCentralizer_lieZero`), and `𝔤_y = 𝔷 ⊕ 𝔤⁰_y` with `G_y = Z_G(X)`
and `𝔤⁰_y = 𝔤⁰_X`, so `c := c' ∘ T⁻¹` matches `c'` on `𝔤_y` via `jHat_eq_of_central`;
`exists_nhds_forall_hasGermExpansion_of_lie` then yields the expansion at `y`. -/
theorem exists_nhds_forall_hasGermExpansion_of_lie_exp (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero), IsOpen ω → d.IsConjSmall ω₀ ω →
      ∀ (θ : ↥d.G → ℂ) (θ' : ↥d.lieZero → ℂ),
        (∀ X ∈ ω, IsRegularSS d.lieZero (X : d.ambient) → ∀ (a : ↥d.AG) (g : ↥d.G),
          ((g : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) →
          θ ((a : ↥d.G) * g) = (((χ.toHom a)⁻¹ : Circle) : ℂ) * θ g) →
        (∀ X ∈ ω, IsRegularSS d.lieZero (X : d.ambient) → ∀ g : ↥d.G,
          ((g : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) → θ g = θ' X) →
        ∀ (ψ : NontrivialAddChar F) (X : ↥d.lieZero), X ∈ ω → IsSS F (X : d.ambient) →
          (∃ c', HasGermExpansionLie d.G d.lieZero d.bilin ψ θ' (X : d.ambient) c') →
          ∀ y : ↥d.G, ((y : d.ambientˣ) : d.ambient) = expA F (X : d.ambient) →
            ∃ c, HasGermExpansion d.G d.lie d.bilin ψ θ y c := by
  classical
  obtain ⟨ω₁, hω₁, hexp⟩ := d.exists_nhds_forall_hasGermExpansion_of_lie χ
  obtain ⟨Uc, hUc, hcomm⟩ := exists_nhds_commute_expA_conj_iff F (A := d.ambient)
  obtain ⟨Us, hUs, hssexp⟩ := exists_nhds_isSS_expA F (A := d.ambient)
  refine ⟨ω₁ ∩ Uc ∩ Us, inter_mem (inter_mem hω₁ hUc) hUs,
    fun ω hω hsmall θ θ' hθχ hθθ' ψ X hXω hXss ⟨c', hc'⟩ y hy => ?_⟩
  obtain ⟨g₀, X₁, hX₁, hXg⟩ := hsmall X hXω
  set u : d.ambientˣ := (g₀ : d.ambientˣ)
  have hXu : (X : d.ambient) = (u : d.ambient) * X₁ * ((u⁻¹ : d.ambientˣ) : d.ambient) := hXg
  -- centralizers
  have hyX : ∀ W : d.ambient, Commute W ((y : d.ambientˣ) : d.ambient) ↔
      Commute W (X : d.ambient) :=
    fun W => by rw [hy, hXu]; exact hcomm u X₁ hX₁.1.2 W
  have hG : grpCentralizer d.G (y : d.ambientˣ) = lieGrpCentralizer d.G (X : d.ambient) :=
    grpCentralizer_eq_lieGrpCentralizer hyX
  have h𝔪 : lieCentralizer d.lieZero (X : d.ambient) =
      lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient) :=
    (lieCentralizer_eq_of_commute_iff hyX).symm
  -- `y` is semisimple
  have hyss : IsSS F ((y : d.ambientˣ) : d.ambient) := by
    have hX₁ss : IsSS F X₁ := by rw [hXu] at hXss; exact (isSS_units_conj u X₁).mp hXss
    rw [hy, hXu, expA_units_conj]
    exact (isSS_units_conj u _).mpr (hssexp X₁ hX₁.2 hX₁ss)
  -- `𝔥 = 𝔤_y = 𝔷 ⊕ 𝔤⁰_y`
  have hsum := d.lieCentralizer_lie_eq_lieCenter_sup ((y : d.ambientˣ) : d.ambient)
  have hdisj := d.disjoint_lieCenter_lieCentralizer_lieZero ((y : d.ambientˣ) : d.ambient)
  have hcen : ∀ Z ∈ d.lieCenter, ∀ a : d.ambient, Commute Z a :=
    fun Z hZ a => d.commute_of_mem_lieCenter hZ a
  have horth : ∀ Z ∈ d.lieCenter, ∀ Y ∈ lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient),
      d.bilin Z Y = 0 := fun Z hZ Y hY => by
    rw [GGPData.bilin_apply, d.commute_of_mem_lieCenter hZ Y, ← GGPData.bilin_apply]
    exact d.bilin_lieCentralizer_lieZero_lieCenter hY hZ
  have hnd𝔥 := restrictForm_lieCentralizer_nondegenerate d y hyss
  have hnd𝔪 :
      (restrictForm (lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient))
        d.bilin).Nondegenerate := by
    rw [← h𝔪]; exact d.restrictForm_lieCentralizer_lieZero_nondegenerate X.property hXss
  have hG𝔪 : ∀ g ∈ grpCentralizer d.G (y : d.ambientˣ),
      ∀ Y ∈ lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient),
      (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈
        lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient) :=
    fun g hg Y hY => conj_mem_lieCentralizer (fun g hg Y hY => d.conj_mem_lie0 ⟨g, hg⟩ hY) hg hY
  have hle : lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient) ≤
      lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient) :=
    fun W hW => mem_of_toSubmodule_eq_sup_right hsum hW
  have hnil : ∀ N ∈ lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient), IsNilpotent N →
      N ∈ lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient) := fun N hN hn => by
    obtain ⟨hNl, hNy⟩ := mem_lieCentralizer.mp hN
    exact mem_lieCentralizer.mpr ⟨d.mem_lie0_of_isNilpotent hNl hn, hNy⟩
  obtain ⟨E, hE⟩ := exists_nilOrbitEquiv_of_le (G := grpCentralizer d.G (y : d.ambientˣ)) hle hnil
  let C := nilOrbitCongr (G := lieGrpCentralizer d.G (X : d.ambient)) hG.symm h𝔪
  let T := C.trans E
  set c : NilOrbit (grpCentralizer d.G (y : d.ambientˣ))
      (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)) → ℂ := fun O₁ => c' (T.symm O₁)
  have hcfin : (Function.support c).Finite :=
    (hc'.1.preimage T.symm.injective.injOn).subset fun _ h => h
  have hmatch : ∀ Y ∈ lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient),
      IsRegularSS (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)) Y →
      ∑ᶠ O₁, c O₁ * jHat (grpCentralizer d.G (y : d.ambientˣ))
          (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)) d.bilin ψ O₁ Y =
        ∑ᶠ O₁, c' O₁ * jHat (lieGrpCentralizer d.G (X : d.ambient))
          (lieCentralizer d.lieZero (X : d.ambient)) d.bilin ψ O₁
          (Y - d.cenAlg (d.cenCoord Y)) := by
    intro Y hY hYr
    set Z := d.cenAlg (d.cenCoord Y)
    have hZ : Z ∈ d.lieCenter := d.cenAlg_mem_lieCenter _
    have hY₀ : Y - Z ∈ lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient) := by
      obtain ⟨hYl, hYy⟩ := mem_lieCentralizer.mp hY
      refine mem_lieCentralizer.mpr ⟨d.sub_cenAlg_cenCoord_mem_lie0 hYl, ?_⟩
      rw [mul_sub, sub_mul, hYy, d.commute_of_mem_lieCenter hZ ((y : d.ambientˣ) : d.ambient)]
    have hYZ : Z + (Y - Z) = Y := add_sub_cancel Z Y
    rw [← finsum_comp_equiv T]
    refine finsum_congr fun O₁ => ?_
    simp only [c, Equiv.symm_apply_apply]
    congr 1
    have hex := d.exists_isOrbitMeasure_isJHat_lieGrpCentralizer_lieZero ψ X.property hXss O₁
    have hg' := (exists_isOrbitMeasure_nilOrbitCongr_iff hG.symm h𝔪 d.bilin ψ O₁).mpr hex
    have hC : (Subtype.val '' nilOrbitSet (E (C O₁)) : Set d.ambient) =
        Subtype.val '' nilOrbitSet (C O₁) := hE _
    have key := jHat_eq_of_central ψ hsum hdisj hcen (fun Z hZ => d.isSS_of_mem_lieCenter hZ)
      horth hnd𝔥 hnd𝔪 hG𝔪 (fun O₂ μ ν hμ hν => isOrbitMeasure_unique d ψ y hyss O₂ μ ν hμ hν)
      (isOpen_setOf_isRegularSS_lieCentralizer d y hyss) hC hg'.1 hg'.2 hZ hY₀ (hYZ.symm ▸ hYr)
    rw [hYZ] at key
    rw [show T O₁ = E (C O₁) from rfl, key]
    exact jHat_nilOrbitCongr hG.symm h𝔪 d.bilin ψ O₁ _
  exact ⟨c, hexp ψ ω hω θ θ' hθχ hθθ' X hXω hXss u X₁ hX₁.1.1 hXu c' hc' y hy c hcfin hmatch⟩

end GGPData

end GSpinGGP
