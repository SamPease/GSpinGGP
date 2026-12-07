/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.JHatLieZeroExists
import GSpinGGP.TraceFormula.LieDescent

/-!
# Local expansions of `θ_ω` on the Lie algebra

For a quasi-character `θ` on `G(F)` and a small descent neighbourhood `ω` of `0` in `𝔤⁰(F)`, the
function `θ_ω = liftLie ω θ` (`θ_ω(X) = θ(e^X)` on `ω`, `0` off `ω`) has a local expansion
`θ_ω(X + Y) = Σ_{O'} c_{O'} ĵ(O', Y)` at every semisimple `X ∈ ω`
(`GGPData.exists_nhds_hasGermExpansionLie_liftLie`; Thesis Prop 12.1.1, BP Astérisque 418,
Prop 11.2.1 and §4.4–4.6).  For `y = e^X`, `G_y = Z_G(X)` and `𝔤_y = 𝔷 ⊕ 𝔤⁰_X`; the nilpotent
orbits of `𝔤_y` are those of `𝔤⁰_X`, `ĵ_{𝔤_y}(O, Y) = ĵ_{𝔤⁰_X}(O', Y)` for `Y ∈ 𝔤⁰_X` regular,
and `e^{X + Y} = y e^Y`, so the expansion of `θ` at `y` is one of `θ_ω` at `X`.

As a consequence the Lie-algebra form of Thesis (12.1.13) holds for every `θ ∈ QC(G(F), χ)`
vanishing on the regular set off `A_G(F)·Ω₀` (`exists_nhds_mGeomS_eq_mGeomLieS_liftLie_of_mem_QC`).
-/

noncomputable section

open MeasureTheory Filter Topology

open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F) (ψ : NontrivialAddChar F)

/-- **Local expansions of `θ_ω` at semisimple points of `ω`** (Thesis Prop 12.1.1;
BP Astérisque 418, Prop 11.2.1, proof, and §4.4–4.6).  There is a neighbourhood `ω₀` of `0` such
that for every descent neighbourhood `ω ⊆ ω₀^{G(F)}` and every quasi-character `θ` on `G(F)`, the
function `θ_ω = liftLie ω θ` has a local expansion at every semisimple `X ∈ ω`.

Let `y = e^X`.  Since `X` is conjugate to an element of `ω₀`, `y` is semisimple, `y` and `X` have
the same commutant, so `G_y = Z_G(X)` and `𝔤⁰_y = 𝔤⁰_X` (`exists_nhds_commute_expA_conj_iff`).
Let `c` be the expansion of `θ` at `y`.  Write `𝔤_y = 𝔷 ⊕ 𝔤⁰_y`; nilpotent elements of `𝔤_y` lie in
`𝔤⁰_y`, so the orbits correspond, `O' ↦ T O'`.  For `Y ∈ 𝔤⁰_X` small and regular in `𝔤⁰_X`,
`X + Y ∈ ω`, `e^{X + Y} = y e^Y` (`X`, `Y` commute), `Y` is regular in `𝔤_y`
(`isRegularSS_central_add_of_isRegularSS_in`) and `ĵ_{𝔤_y}(T O', Y) = ĵ_{𝔤⁰_X}(O', Y)`
(`jHat_eq_of_central`, with orbit measures and `ĵ` on `𝔤⁰_X` from
`exists_isOrbitMeasure_isJHat_lieGrpCentralizer_lieZero`).  Hence
`θ_ω(X + Y) = θ(y e^Y) = Σ_O c_O ĵ_{𝔤_y}(O, Y) = Σ_{O'} c_{T O'} ĵ_{𝔤⁰_X}(O', Y)`.

The neighbourhood `ω₀` does not depend on the character `ψ`. -/
theorem exists_nhds_forall_hasGermExpansionLie_liftLie :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ (ψ : NontrivialAddChar F) (θ : ↥d.G → ℂ), IsQuasiCharacter d.G d.lie d.bilin ψ θ →
      ∀ X ∈ ω, IsSS F ((X : ↥d.lieZero) : d.ambient) →
        ∃ c, HasGermExpansionLie d.G d.lieZero d.bilin ψ (d.liftLie ω θ) (X : d.ambient) c := by
  classical
  let _ := isTopologicalRing_of_moduleTopology F d.ambient
  obtain ⟨Uc, hUc, hcomm⟩ := exists_nhds_commute_expA_conj_iff F (A := d.ambient)
  obtain ⟨Ua, hUa, hadd⟩ := expA_add_of_commute F (A := d.ambient)
  obtain ⟨Us, hUs, hssexp⟩ := exists_nhds_isSS_expA F (A := d.ambient)
  refine ⟨Uc ∩ Ua ∩ Us, inter_mem (inter_mem hUc hUa) hUs,
    fun ω Ω₀ hω hsmall ψ θ hθ X hXω hXss => ?_⟩
  obtain ⟨eh, heh⟩ := hω.exp_homeo
  obtain ⟨g₀, X₁, hX₁, hXg⟩ := hsmall X hXω
  set u : d.ambientˣ := (g₀ : d.ambientˣ)
  set Xa : d.ambient := ((X : ↥d.lieZero) : d.ambient) with hXa
  have hXu : Xa = (u : d.ambient) * X₁ * ((u⁻¹ : d.ambientˣ) : d.ambient) := hXg
  -- `y = e^X`
  set y : ↥d.G := ((eh ⟨X, hXω⟩ : ↥Ω₀) : ↥d.G)
  have hy : ((y : d.ambientˣ) : d.ambient) = expA F Xa := heh ⟨X, hXω⟩
  have hyX : ∀ W : d.ambient, Commute W ((y : d.ambientˣ) : d.ambient) ↔ Commute W Xa := by
    intro W
    rw [hy, hXu]
    exact hcomm u X₁ hX₁.1.1 W
  have hG : grpCentralizer d.G (y : d.ambientˣ) = lieGrpCentralizer d.G Xa :=
    grpCentralizer_eq_lieGrpCentralizer hyX
  have h𝔪 : lieCentralizer d.lieZero Xa = lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient) :=
    (lieCentralizer_eq_of_commute_iff hyX).symm
  have hyss : IsSS F ((y : d.ambientˣ) : d.ambient) := by
    have hX₁ss : IsSS F X₁ := by rw [hXu] at hXss; exact (isSS_units_conj u X₁).mp hXss
    rw [hy, hXu, expA_units_conj]
    exact (isSS_units_conj u _).mpr (hssexp X₁ hX₁.2 hX₁ss)
  -- the expansion of `θ` at `y`
  obtain ⟨c, hcfin, ωy, hωy, hcexp⟩ := hθ.2 y hyss
  -- `𝔥 = 𝔤_y = 𝔷 ⊕ 𝔤⁰_y`
  have hsum := d.lieCentralizer_lie_eq_lieCenter_sup ((y : d.ambientˣ) : d.ambient)
  have hdisj := d.disjoint_lieCenter_lieCentralizer_lieZero ((y : d.ambientˣ) : d.ambient)
  have hcen : ∀ Z ∈ d.lieCenter, ∀ a : d.ambient, Commute Z a :=
    fun Z hZ a => d.commute_of_mem_lieCenter hZ a
  have horth : ∀ Z ∈ d.lieCenter, ∀ Y ∈ lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient),
      d.bilin Z Y = 0 :=
    fun Z hZ Y hY => by
      rw [GGPData.bilin_apply, d.commute_of_mem_lieCenter hZ Y, ← GGPData.bilin_apply]
      exact d.bilin_lieCentralizer_lieZero_lieCenter hY hZ
  have hnd𝔥 := restrictForm_lieCentralizer_nondegenerate d y hyss
  have hnd𝔪 :
      (restrictForm (lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient))
        d.bilin).Nondegenerate := by
    rw [← h𝔪]; exact d.restrictForm_lieCentralizer_lieZero_nondegenerate X.2 hXss
  have hG𝔪 : ∀ g ∈ grpCentralizer d.G (y : d.ambientˣ),
      ∀ Y ∈ lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient),
      (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈
        lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient) :=
    fun g hg Y hY => conj_mem_lieCentralizer (fun g hg Y hY => d.conj_mem_lie0 ⟨g, hg⟩ hY) hg hY
  have hle : lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient) ≤
      lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient) :=
    fun W hW => mem_of_toSubmodule_eq_sup_right hsum hW
  have hnil : ∀ N ∈ lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient), IsNilpotent N →
      N ∈ lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient) :=
    fun N hN hn => by
      obtain ⟨hNl, hNy⟩ := mem_lieCentralizer.mp hN
      exact mem_lieCentralizer.mpr ⟨d.mem_lie0_of_isNilpotent hNl hn, hNy⟩
  obtain ⟨E, hE⟩ := exists_nilOrbitEquiv_of_le (G := grpCentralizer d.G (y : d.ambientˣ)) hle hnil
  -- orbits of `𝔤⁰_X` to orbits of `𝔤_y`
  let C := nilOrbitCongr (G := lieGrpCentralizer d.G Xa) hG.symm h𝔪
  let T := C.trans E
  refine ⟨fun O' => c (T O'), ?_, ?_⟩
  · exact (hcfin.preimage T.injective.injOn).subset fun O' h => h
  -- neighbourhoods of `0` for `Y`
  have hN1 : {Y : d.ambient | ∀ h : Xa + Y ∈ d.lieZero, (⟨Xa + Y, h⟩ : ↥d.lieZero) ∈ ω} ∈
      𝓝 (0 : d.ambient) := by
    obtain ⟨t, ht, htω⟩ := isOpen_induced_iff.mp hω.isOpen
    have hXt : Xa ∈ t := by
      have : X ∈ Subtype.val ⁻¹' t := by rw [htω]; exact hXω
      exact this
    have hcont : Continuous fun Y : d.ambient => Xa + Y := continuous_const.add continuous_id
    have h1 : (fun Y : d.ambient => Xa + Y) ⁻¹' t ∈ 𝓝 (0 : d.ambient) :=
      hcont.continuousAt.preimage_mem_nhds (by rw [add_zero]; exact ht.mem_nhds hXt)
    filter_upwards [h1] with Y hY h
    have : (⟨Xa + Y, h⟩ : ↥d.lieZero) ∈ Subtype.val ⁻¹' t := hY
    rwa [htω] at this
  have hN3 : {Y : d.ambient | ((u⁻¹ : d.ambientˣ) : d.ambient) * Y * (u : d.ambient) ∈ Ua} ∈
      𝓝 (0 : d.ambient) := by
    have hcont : Continuous fun Y : d.ambient =>
        ((u⁻¹ : d.ambientˣ) : d.ambient) * Y * (u : d.ambient) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hUa)
  refine ⟨_, inter_mem (inter_mem hN1 hN3) hωy,
    fun Y ⟨⟨hYω, hYu⟩, hYy⟩ hY hYreg Z hZ => ?_⟩
  obtain ⟨-, hYX⟩ := mem_lieCentralizer.mp hY
  have hYX' : Commute Y Xa := hYX.symm
  -- `Y ∈ 𝔤⁰_y ⊆ 𝔤_y`, regular in `𝔤_y`
  have hYm : Y ∈ lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient) := h𝔪 ▸ hY
  have hYh : Y ∈ lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient) := hle hYm
  have hYregm : IsRegularSS (lieCentralizer d.lieZero ((y : d.ambientˣ) : d.ambient)) Y :=
    h𝔪 ▸ hYreg
  have hYregh : IsRegularSS (lieCentralizer d.lie ((y : d.ambientˣ) : d.ambient)) Y := by
    have h := isRegularSS_central_add_of_isRegularSS_in hsum (fun Z hZ a _ => hcen Z hZ a)
      (zero_mem d.lieCenter) (d.isSS_of_mem_lieCenter (zero_mem _)) hYm hYregm
    rwa [zero_add] at h
  -- `Z = X + Y ∈ ω` and `e^{X + Y} = y e^Y`
  have hZω : Z ∈ ω := by
    have hXY : Xa + Y ∈ d.lieZero := hZ ▸ Z.2
    have h := hYω hXY
    have hZeq : Z = ⟨Xa + Y, hXY⟩ := Subtype.ext hZ
    rwa [hZeq]
  have hexpXY : expA F (Xa + Y) = expA F Xa * expA F Y := by
    set Y' := ((u⁻¹ : d.ambientˣ) : d.ambient) * Y * (u : d.ambient)
    have hY' : Y = (u : d.ambient) * Y' * ((u⁻¹ : d.ambientˣ) : d.ambient) := by
      simp [Y', mul_assoc]
    have hcY : Commute X₁ Y' := by
      have h := hYX'.symm
      rw [hXu, hY'] at h
      rw [commute_units_conj_iff] at h
      simpa [mul_assoc] using h
    have hs : Xa + Y = (u : d.ambient) * (X₁ + Y') * ((u⁻¹ : d.ambientˣ) : d.ambient) := by
      rw [hXu, hY', mul_add, add_mul]
    rw [hs, expA_units_conj, hadd X₁ hX₁.1.2 Y' hYu hcY, hXu, expA_units_conj, hY',
      expA_units_conj]
    simp [mul_assoc]
  set g : ↥d.G := ((eh ⟨Z, hZω⟩ : ↥Ω₀) : ↥d.G)
  have hg : ((g : d.ambientˣ) : d.ambient) = expA F (Z : d.ambient) := heh ⟨Z, hZω⟩
  have hgy : ((g : d.ambientˣ) : d.ambient) = ((y : d.ambientˣ) : d.ambient) * expA F Y := by
    rw [hg, hZ, hexpXY, hy]
  rw [d.liftLie_eq θ hZω hg, hcexp Y hYy hYh hYregh g hgy, ← finsum_comp_equiv T]
  refine finsum_congr fun O' => ?_
  congr 1
  -- `ĵ_{𝔤_y}(T O', Y) = ĵ_{𝔤⁰_X}(O', Y)`
  have hex := d.exists_isOrbitMeasure_isJHat_lieGrpCentralizer_lieZero ψ X.2 hXss O'
  have hg' := (exists_isOrbitMeasure_nilOrbitCongr_iff hG.symm h𝔪 d.bilin ψ O').mpr hex
  have hC : (Subtype.val '' nilOrbitSet (E (C O')) : Set d.ambient) =
      Subtype.val '' nilOrbitSet (C O') := hE _
  have h0Y : (0 : d.ambient) + Y = Y := zero_add Y
  have key := jHat_eq_of_central ψ hsum hdisj hcen (fun Z hZ => d.isSS_of_mem_lieCenter hZ) horth
    hnd𝔥 hnd𝔪 hG𝔪 (fun O₂ μ ν hμ hν => isOrbitMeasure_unique d ψ y hyss O₂ μ ν hμ hν)
    (isOpen_setOf_isRegularSS_lieCentralizer d y hyss) hC hg'.1 hg'.2 (zero_mem d.lieCenter) hYm
    (h0Y.symm ▸ hYregh)
  rw [h0Y] at key
  rw [show T O' = E (C O') from rfl, key]
  exact jHat_nilOrbitCongr hG.symm h𝔪 d.bilin ψ O' _

/-- **Local expansions of `θ_ω` at semisimple points of `ω`** for a fixed character `ψ`
(`exists_nhds_forall_hasGermExpansionLie_liftLie`; Thesis Prop 12.1.1, BP Astérisque 418,
Prop 11.2.1, proof). -/
theorem exists_nhds_hasGermExpansionLie_liftLie :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ θ : ↥d.G → ℂ, IsQuasiCharacter d.G d.lie d.bilin ψ θ →
      ∀ X ∈ ω, IsSS F ((X : ↥d.lieZero) : d.ambient) →
        ∃ c, HasGermExpansionLie d.G d.lieZero d.bilin ψ (d.liftLie ω θ) (X : d.ambient) c := by
  obtain ⟨ω₀, hω₀, h⟩ := d.exists_nhds_forall_hasGermExpansionLie_liftLie
  exact ⟨ω₀, hω₀, fun ω Ω₀ hω hsmall θ hθ => h ω Ω₀ hω hsmall ψ θ hθ⟩

/-- **Thesis (12.1.13)** for `θ_ω = liftLie ω θ`, unconditionally: for a small descent
neighbourhood `ω` and `θ ∈ QC(G(F), χ)` vanishing on the regular set off `A_G(F)·Ω₀`,
`m_{geom,s}(θ) = m^Lie_{geom,s}(θ_ω)` for every `s` (BP Astérisque 418, Prop 11.2.1, proof).
The local expansions of `θ_ω` required by `exists_nhds_mGeomS_eq_mGeomLieS_liftLie` are
`exists_nhds_hasGermExpansionLie_liftLie`. -/
theorem exists_nhds_mGeomS_eq_mGeomLieS_liftLie_of_mem_QC (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ (d.AG : Set ↥d.G) * Ω₀ → θ g = 0) →
        ∀ s : ℝ, mGeomS ψ d θ s = d.mGeomLieS ψ (d.liftLie ω θ) s := by
  obtain ⟨ω₁, hω₁, h1⟩ := d.exists_nhds_mGeomS_eq_mGeomLieS_liftLie ψ hW hV χ
  obtain ⟨ω₂, hω₂, h2⟩ := d.exists_nhds_hasGermExpansionLie_liftLie ψ
  exact ⟨ω₁ ∩ ω₂, inter_mem hω₁ hω₂, fun ω Ω₀ hω hsmall θ hθ h0 =>
    h1 ω Ω₀ hω hsmall.of_inter_left θ hθ h0
      (fun X hX hss => h2 ω Ω₀ hω hsmall.of_inter_right θ (hθ.1 ψ) X hX hss)⟩

end GGPData

end GSpinGGP
