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
* `GGPData.exists_hasGermExpansion_mul_AG`: shifting a local expansion at `y` to `a y`
  (`a ∈ A_G(F)`) under left equivariance.
* `GGPData.exists_nhds_exists_mem_QC_liftLie_eq` and `GGPData.exists_nhds_transfer_lieQC`:
  transferring a Lie quasi-character `θ'` vanishing off a small descent neighbourhood `ω` to a
  quasi-character `Θ ∈ QC d χ` vanishing off `A_G(F)·Ω₀`, with `liftLie ω Θ = θ'` on `𝔤⁰_reg`
  and `VanishesNearOne d Θ` whenever `θ'` vanishes near `0`.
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

/-- **Central shift of a local expansion**: if `θ(a g) = α θ(g)` for `a ∈ A_G(F)` and `θ` has a
local expansion at `y`, then `θ` has a local expansion at `a y`.  The centralizers `G_{a y} = G_y`
and `𝔤_{a y} = 𝔤_y` coincide (`grpCentralizer_mul_AG`, `lieCentralizer_mul_AG`), so scaling the
coefficients by `α` and transporting along the centralizer equalities (`exists_coeff_transport`)
gives the expansion at `a y`. -/
theorem exists_hasGermExpansion_mul_AG (ψ : NontrivialAddChar F) {θ : ↥d.G → ℂ} (a : ↥d.AG)
    (α : ℂ) (hshift : ∀ g : ↥d.G, θ ((a : ↥d.G) * g) = α * θ g) {y : ↥d.G}
    (hexp : ∃ c, HasGermExpansion d.G d.lie d.bilin ψ θ y c) :
    ∃ c, HasGermExpansion d.G d.lie d.bilin ψ θ ((a : ↥d.G) * y) c := by
  obtain ⟨c_y, hfin, ω, hω, hexp⟩ := hexp
  have hH : grpCentralizer d.G (((a : ↥d.G) * y : ↥d.G) : d.ambientˣ) =
      grpCentralizer d.G (y : d.ambientˣ) := grpCentralizer_mul_AG d a y
  have h𝔥 : lieCentralizer d.lie ((((a : ↥d.G) * y : ↥d.G) : d.ambientˣ) : d.ambient) =
      lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient) := lieCentralizer_mul_AG d a y
  have hfinα : (Function.support (fun O => α * c_y O)).Finite :=
    hfin.subset fun _ hO => right_ne_zero_of_mul hO
  obtain ⟨c, hfin', hsum, -⟩ := exists_coeff_transport ψ d.bilin _ _ _ _ hH h𝔥
    (fun O => α * c_y O)
  refine ⟨c, hfin'.mpr hfinα, ω, hω, fun X hX hXc hXr g hg => ?_⟩
  set g' : ↥d.G := ((a⁻¹ : ↥d.AG) : ↥d.G) * g
  have hgg' : g = (a : ↥d.G) * g' := by simp [g']
  have hg' : ((g' : d.ambientˣ) : d.ambient) = ((y : d.ambientˣ) : d.ambient) * expA F X := by
    have hval : ((g' : d.ambientˣ) : d.ambient) =
        ((((a : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) *
          ((g : d.ambientˣ) : d.ambient) := rfl
    rw [hval, hg, Subgroup.coe_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, Units.inv_mul,
      one_mul]
  rw [hgg', hshift g', hexp X hX (h𝔥 ▸ hXc) (h𝔥 ▸ hXr) g' hg', hsum X, mul_finsum]
  refine finsum_congr fun O => ?_
  ring

/-- **Lie → group transfer of quasi-characters near `1`** (Thesis Prop 12.1.1(i),
(12.1.12)–(12.1.13); BP Astérisque 418, Prop 11.2.1, §11.2 p. 244).  There is a neighbourhood `ω₀`
of `0` such that for every descent neighbourhood `(ω, Ω₀)` with `ω ⊆ ω₀^{G(F)}` and every Lie
quasi-character `θ'` on `𝔤⁰(F)` (for all `ψ'`) vanishing on `𝔤⁰_reg(F) ∖ ω`, there is
`Θ ∈ QC(G(F), χ⁻¹)` vanishing off `A_G(F)·Ω₀`, with `liftLie ω Θ = θ'` on `𝔤⁰_reg(F)`, and
vanishing near `1` whenever `θ'` vanishes near `0`.

Construction: `Θ(a e^X) = χ(a)⁻¹ θ'(X)` on `A_G(F)·Ω₀` (well-defined by injectivity of
`(a, X) ↦ a e^X`, `exists_nhds_isOpenEmbedding_AG_mul_exp`) and `0` off `A_G(F)·Ω₀`.
* `χ`-equivariance holds everywhere on `G(F)`.
* Conjugation invariance on `G_reg(F)`: `A_G(F)` is central, `e^{gXg⁻¹} = g e^X g⁻¹`, and
  `a e^X ∈ G_reg(F)` forces `X ∈ 𝔤⁰_reg(F)` (`mul_mem_regularSet_of_mem_AG`,
  `exists_nhds_isRegularSS_lieZero_of_expA_conj`).
* Local expansions: at semisimple `x = a e^X ∈ A_G(F)·Ω₀`, `e^X` is semisimple (`isSS_mul_AG`),
  hence `X` is semisimple (`exists_nhds_isSS_of_isSS_expA_conj`), giving an expansion at `e^X`
  (`exists_nhds_forall_hasGermExpansion_of_lie_exp`) and then at `a e^X`
  (`exists_hasGermExpansion_mul_AG`); at `x ∉ A_G(F)·Ω₀`, the zero expansion works since
  `A_G(F)·Ω₀` is closed (`hasGermExpansion_zero_of_notMem_isClosed`).
* Vanishing near `1`: `(a, X) ↦ a e^X` is an open map sending `(1, 0)` to `1`, so `A_G(F)·e^{U ∩ ω}`
  is a neighbourhood of `1` on whose regular elements `Θ` vanishes. -/
theorem exists_nhds_exists_mem_QC_liftLie_eq (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ θ' : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
        (∀ X : ↥d.lieZero, X ∉ ω → IsRegularSS d.lieZero (X : d.ambient) → θ' X = 0) →
        ∃ Θ ∈ QC d χ,
          (∀ g : ↥d.G, g ∉ (d.AG : Set ↥d.G) * Ω₀ → Θ g = 0) ∧
          (∀ X : ↥d.lieZero, IsRegularSS d.lieZero (X : d.ambient) → d.liftLie ω Θ X = θ' X) ∧
          ((∃ U ∈ 𝓝 (0 : ↥d.lieZero), ∀ X ∈ U, IsRegularSS d.lieZero (X : d.ambient) → θ' X = 0) →
            VanishesNearOne d Θ) := by
  classical
  obtain ⟨ω₁, hω₁, hexp⟩ := d.exists_nhds_forall_hasGermExpansion_of_lie_exp χ
  obtain ⟨ω₂, hω₂, hreg⟩ := d.exists_nhds_isRegularSS_lieZero_of_expA_conj
  obtain ⟨ω₃, hω₃, hss⟩ := exists_nhds_isSS_of_isSS_expA_conj F (A := d.ambient)
  obtain ⟨ω₄, hω₄, hopen⟩ := d.exists_nhds_isOpenEmbedding_AG_mul_exp
  refine ⟨ω₁ ∩ ω₂ ∩ ω₃ ∩ ω₄, inter_mem (inter_mem (inter_mem hω₁ hω₂) hω₃) hω₄,
    fun ω Ω₀ hω hsmall θ' hθ' hoff => ?_⟩
  have hsm1 : d.IsConjSmall ω₁ ω := hsmall.of_inter_left.of_inter_left.of_inter_left
  have hsm2 : d.IsConjSmall ω₂ ω := hsmall.of_inter_left.of_inter_left.of_inter_right
  have hsm3 : d.IsConjSmall ω₃ ω := hsmall.of_inter_left.of_inter_right
  have hsm4 : d.IsConjSmall ω₄ ω := hsmall.of_inter_right
  obtain ⟨e, he⟩ := hω.exp_homeo
  set Ψ : ↥d.AG × ↥ω → ↥d.G := fun p => (p.1 : ↥d.G) * ((e p.2 : ↥Ω₀) : ↥d.G) with hΨdef
  have hΨopen : IsOpenEmbedding Ψ := hopen ω Ω₀ hω hsm4 e he
  have hΨinj : Function.Injective Ψ := hΨopen.injective
  have hrange : Set.range Ψ = (d.AG : Set ↥d.G) * Ω₀ := by
    ext g
    constructor
    · rintro ⟨⟨a, X⟩, rfl⟩
      exact ⟨a, a.property, (e X : ↥d.G), (e X).property, rfl⟩
    · rintro ⟨a, ha, y, hy, rfl⟩
      refine ⟨(⟨a, ha⟩, e.symm ⟨y, hy⟩), ?_⟩
      simp [Ψ]
  let Θ : ↥d.G → ℂ := fun g =>
    if h : ∃ p : ↥d.AG × ↥ω, Ψ p = g
    then (((χ.toHom h.choose.1)⁻¹ : Circle) : ℂ) * θ' h.choose.2
    else 0
  have hΘ_apply : ∀ (a : ↥d.AG) (X : ↥ω),
      Θ (Ψ (a, X)) = (((χ.toHom a)⁻¹ : Circle) : ℂ) * θ' X := by
    intro a X
    have h : ∃ p : ↥d.AG × ↥ω, Ψ p = Ψ (a, X) := ⟨(a, X), rfl⟩
    simp only [Θ, h, ↓reduceDIte]
    rw [hΨinj h.choose_spec]
  have hΘ_off : ∀ g : ↥d.G, g ∉ (d.AG : Set ↥d.G) * Ω₀ → Θ g = 0 := by
    intro g hg
    rw [← hrange] at hg
    exact dite_eq_right_of_eq_false (eq_false hg)
  have hΘ_exp : ∀ (X : ↥d.lieZero) (hX : X ∈ ω) (g : ↥d.G),
      ((g : d.ambientˣ) : d.ambient) = expA F (X : d.ambient) → Θ g = θ' X := by
    intro X hX g hg
    have hge : g = Ψ (1, ⟨X, hX⟩) := by
      apply Subtype.ext; apply Units.ext
      change ((g : d.ambientˣ) : d.ambient) =
        (((1 : ↥d.G) * ((e ⟨X, hX⟩ : ↥Ω₀) : ↥d.G) : ↥d.G) : d.ambientˣ)
      rw [one_mul, he ⟨X, hX⟩, hg]
    rw [hge, hΘ_apply]
    simp
  have hΘ_chi : ∀ (a : ↥d.AG) (g : ↥d.G),
      Θ ((a : ↥d.G) * g) = (((χ.toHom a)⁻¹ : Circle) : ℂ) * Θ g := by
    intro a g
    by_cases hg : g ∈ Set.range Ψ
    · obtain ⟨⟨b, X⟩, rfl⟩ := hg
      have hab : (a : ↥d.G) * Ψ (b, X) = Ψ (a * b, X) := by
        simp [Ψ, mul_assoc]
      rw [hab, hΘ_apply (a * b) X, hΘ_apply b X, map_mul, mul_inv, Circle.coe_mul]
      ring
    · have hag : (a : ↥d.G) * g ∉ Set.range Ψ := by
        rintro ⟨⟨b, X⟩, h⟩
        refine hg ⟨(a⁻¹ * b, X), ?_⟩
        change ((a⁻¹ * b : ↥d.AG) : ↥d.G) * ((e X : ↥Ω₀) : ↥d.G) = g
        rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
        exact inv_mul_eq_of_eq_mul (h : (b : ↥d.G) * ((e X : ↥Ω₀) : ↥d.G) = (a : ↥d.G) * g)
      rw [hrange] at hg hag
      rw [hΘ_off _ hag, hΘ_off _ hg, mul_zero]
  have hreg_of_Ψ : ∀ (a : ↥d.AG) (X : ↥ω), Ψ (a, X) ∈ regularSet d.G d.lie →
      IsRegularSS d.lieZero (X.val : d.ambient) := by
    intro a X hregΨ
    have hereg : ((e X : ↥Ω₀) : ↥d.G) ∈ regularSet d.G d.lie := by
      have h := mul_mem_regularSet_of_mem_AG d a⁻¹ hregΨ
      simpa [Ψ, mul_assoc] using h
    exact hreg X.val (hsm2 X.val X.property) ((e X : ↥Ω₀) : ↥d.G) (he X) hereg
  refine ⟨Θ, ⟨fun ψ => ⟨?_, ?_⟩, fun a g _ => hΘ_chi a g⟩, hΘ_off, ?_, ?_⟩
  · -- conjugation invariance on `G_reg(F)`
    intro g y hy
    by_cases hyΩ : y ∈ Set.range Ψ
    · obtain ⟨⟨a, X⟩, rfl⟩ := hyΩ
      set Z : ↥d.lieZero := d.adLie0 g X.val
      have hZω : Z ∈ ω := hω.adLie0_mem g X.val X.property
      have hconj : g * Ψ (a, X) * g⁻¹ = Ψ (a, ⟨Z, hZω⟩) := by
        have hcent : (a : ↥d.G) * g = g * (a : ↥d.G) :=
          (Subgroup.mem_center_iff.mp (d.AG_le_center a.property) g).symm
        have heZ : g * ((e X : ↥Ω₀) : ↥d.G) * g⁻¹ = ((e ⟨Z, hZω⟩ : ↥Ω₀) : ↥d.G) := by
          apply Subtype.ext; apply Units.ext
          rw [he ⟨Z, hZω⟩, coe_adLie0, expA_conj_G, ← he X]
          simp [mul_assoc]
        calc g * Ψ (a, X) * g⁻¹
            = (g * (a : ↥d.G)) * ((e X : ↥Ω₀) : ↥d.G) * g⁻¹ := by simp [Ψ, mul_assoc]
          _ = ((a : ↥d.G) * g) * ((e X : ↥Ω₀) : ↥d.G) * g⁻¹ := by rw [hcent]
          _ = (a : ↥d.G) * (g * ((e X : ↥Ω₀) : ↥d.G) * g⁻¹) := by group
          _ = Ψ (a, ⟨Z, hZω⟩) := by rw [heZ]
      have hXreg : (X.val : d.ambient) ∈ regularSetLie d.lieZero :=
        ⟨X.val.property, hreg_of_Ψ a X hy⟩
      have hθZ : θ' Z = θ' X.val := (hθ' ψ).1 g g.property X.val Z hXreg (coe_adLie0 d g X.val)
      rw [hconj, hΘ_apply a ⟨Z, hZω⟩, hΘ_apply a X, hθZ]
    · have hgyΩ : g * y * g⁻¹ ∉ (d.AG : Set ↥d.G) * Ω₀ := by
        intro h
        have hy' := hω.isInvariantClopen.2.2.1 g⁻¹ _ h
        rw [show g⁻¹ * (g * y * g⁻¹) * g⁻¹⁻¹ = y by group, ← hrange] at hy'
        exact hyΩ hy'
      rw [hrange] at hyΩ
      rw [hΘ_off _ hgyΩ, hΘ_off _ hyΩ]
  · -- local expansions at every semisimple `x ∈ G(F)`
    intro x hx
    by_cases hxΩ : x ∈ Set.range Ψ
    · obtain ⟨⟨a, X⟩, rfl⟩ := hxΩ
      set y : ↥d.G := ((e X : ↥Ω₀) : ↥d.G)
      have hyss : IsSS F ((y : d.ambientˣ) : d.ambient) := by
        have h := isSS_mul_AG d a⁻¹ hx
        simpa [Ψ, y, mul_assoc] using h
      have hXss : IsSS F (X.val : d.ambient) := by
        obtain ⟨g₀, X₁, hX₁, hXg⟩ := hsm3 X.val X.property
        have hyss' : IsSS F (expA F (((g₀ : d.ambientˣ) : d.ambient) * X₁ *
            (((g₀ : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient))) := by
          rw [← hXg, ← he X]
          exact hyss
        rw [hXg]
        exact hss (g₀ : d.ambientˣ) X₁ hX₁ hyss'
      have hexp_y := hexp ω hω.isOpen hsm1 Θ θ' (fun _ _ _ b g _ => hΘ_chi b g)
        (fun X' hX' _ g hg => hΘ_exp X' hX' g hg) ψ X.val X.property hXss ((hθ' ψ).2 X.val hXss)
        y (he X)
      exact d.exists_hasGermExpansion_mul_AG ψ a _ (hΘ_chi a) hexp_y
    · rw [hrange] at hxΩ
      exact ⟨0, hasGermExpansion_zero_of_notMem_isClosed hω.isInvariantClopen.2.1 hΘ_off hxΩ⟩
  · -- `liftLie ω Θ = θ'` on `𝔤⁰_reg(F)`
    intro X hXr
    by_cases hXω : X ∈ ω
    · rw [d.liftLie_eq Θ hXω (he ⟨X, hXω⟩)]
      exact hΘ_exp X hXω _ (he ⟨X, hXω⟩)
    · rw [d.liftLie_of_notMem Θ hXω, hoff X hXω hXr]
  · -- vanishing near `0` gives vanishing near `1`
    rintro ⟨U, hU, hU0⟩
    set U' : Set ↥ω := Subtype.val ⁻¹' U
    have hU' : U' ∈ 𝓝 (⟨0, hω.zero_mem⟩ : ↥ω) :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds hU
    have hW : (Set.univ : Set ↥d.AG) ×ˢ U' ∈ 𝓝 ((1 : ↥d.AG), (⟨0, hω.zero_mem⟩ : ↥ω)) :=
      prod_mem_nhds Filter.univ_mem hU'
    have hΨ1 : Ψ (1, ⟨0, hω.zero_mem⟩) = 1 := by
      dsimp only [Ψ]
      apply Subtype.ext; apply Units.ext
      rw [OneMemClass.coe_one, one_mul, he ⟨0, hω.zero_mem⟩]
      simpa using expA_zero_eq_one F (A := d.ambient)
    refine ⟨Ψ '' ((Set.univ : Set ↥d.AG) ×ˢ U'),
      hΨ1 ▸ hΨopen.isOpenMap.image_mem_nhds hW, ?_⟩
    rintro _ ⟨⟨a, X⟩, ⟨-, hXU⟩, rfl⟩ hg
    rw [hΘ_apply a X, hU0 X.val hXU (hreg_of_Ψ a X hg), mul_zero]

/-- **Lie → group transfer in the exact form consumed by `S2_of_transfer_of_decomp_of_end`**
(Thesis Prop 12.1.1(i), (12.1.12)–(12.1.13); BP Astérisque 418, Prop 11.2.1, §11.2 p. 244):
specialization of `exists_nhds_exists_mem_QC_liftLie_eq`. -/
theorem exists_nhds_transfer_lieQC (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ θ' : ↥d.lieZero → ℂ,
        (∀ ψ' : NontrivialAddChar F, IsLieQuasiCharacter d.G d.lieZero d.bilin ψ' θ') →
        (∀ X : ↥d.lieZero, X ∉ ω → IsRegularSS d.lieZero (X : d.ambient) → θ' X = 0) →
        (∃ U ∈ 𝓝 (0 : ↥d.lieZero), ∀ X ∈ U, IsRegularSS d.lieZero (X : d.ambient) → θ' X = 0) →
        ∃ Θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ (d.AG : Set ↥d.G) * Ω₀ → Θ g = 0) ∧
          (∀ X : ↥d.lieZero, IsRegularSS d.lieZero (X : d.ambient) → d.liftLie ω Θ X = θ' X) ∧
          VanishesNearOne d Θ := by
  obtain ⟨ω₀, hω₀, h⟩ := d.exists_nhds_exists_mem_QC_liftLie_eq χ
  refine ⟨ω₀, hω₀, fun ω Ω₀ hω hsmall θ' hθ' hoff h0 => ?_⟩
  obtain ⟨Θ, hΘ, hΘoff, hΘeq, hΘ1⟩ := h ω Ω₀ hω hsmall θ' hθ' hoff
  exact ⟨Θ, hΘ, fun g _ hg => hΘoff g hg, hΘeq, hΘ1 h0⟩

end GGPData

end GSpinGGP
