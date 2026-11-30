/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LuoClass
import GSpinGGP.TraceFormula.GermExp

/-!
# Germs on the torus slice of the descent to `𝔤⁰`

Ingredients of `torusIntegral_eq_torusIntegralLie_liftLie` (Thesis Prop 12.1.1(iv), with
`j_G^H = 1` near `1`) on the side of the germs:

* `exists_hasGermExpansionLie_thetaFLie`: for `f ∈ S_scusp(𝔤⁰(F))`, `θ_f` has a local expansion
  at every semisimple `D ∈ 𝔤⁰(F)` (neither `W` nor `V` a hyperbolic plane).  The quasi-character
  `θ` on `so(W) ⊕ so(V)` given by Waldspurger 2010 §6.1 Lemme (ii) (clause (c) of
  `luo_lie_geomExpansion_SO`) represents the orbital pairing of `f ∘ ad⁻¹`, so `θ ∘ ad` represents
  that of `f` (`isThetaFLie_of_SO`) and agrees with `θ_f` on `𝔤⁰_reg(F)`; its expansion at `ad D`
  is carried to `D` along `ad` (`hasGermExpansionLie_comp_toSO_of_nilOrbitEquiv`), and expansions
  only read regular values (`hasGermExpansionLie_congr_regularSet`).
* `germLie0_eq_zero_of_eqOn_zero_of_mem`: a Lie germ vanishes where `θ` vanishes on the regular
  set near the point (Lie-algebra form of `germ_eq_zero_of_eqOn_zero_of_mem`).
* `exists_nhds_image_orbitChoice_eq_orbitChoiceLie`: for `X ∈ 𝔱⁰_♮(F)` conjugate to a small
  element and `t = e^X`, the orbit `O_t` of `𝔤_t` (`orbitChoice`) and the orbit `O_X` of `𝔤⁰_X`
  (`orbitChoiceLie`) have the same elements.  Both are chosen by Luo's recipe for the same space
  `W'_t = ker X`; the nilpotent orbits of `𝔤_t` and of `𝔤⁰_X` correspond with the same elements and
  the same regular ones (`𝔤_t = 𝔷 ⊕ 𝔤⁰_X`); and the orbit satisfying the recipe is unique
  (`orbitSpecAt_orbit_unique`).
-/

noncomputable section

open MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F) (ψ : NontrivialAddChar F)

/-- **`θ_f` has a local expansion at every semisimple point of `𝔤⁰`** for `f ∈ S_scusp(𝔤⁰(F))`
(neither `W` nor `V` a hyperbolic plane).  The function `θ` on `so(W) ⊕ so(V)` of
`luo_lie_geomExpansion_SO` is a quasi-character (Waldspurger 2010 §6.1 Lemme (ii)) and `θ ∘ ad`
represents the orbital pairing of `f` (`isThetaFLie_of_SO`), so `θ ∘ ad = θ_f` on `𝔤⁰_reg(F)`
(`isThetaFLie_eqOn_regular`).  The local expansion of `θ` at `ad D` gives one of `θ ∘ ad` at `D`
(`hasGermExpansionLie_comp_toSO_of_nilOrbitEquiv`, with the orbit map of
`exists_nilOrbitEquiv_toSOLin`), which is one of `θ_f` (`hasGermExpansionLie_congr_regularSet`). -/
theorem exists_hasGermExpansionLie_thetaFLie (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {f : ↥d.lieZero → ℂ} (hf : d.IsLieScusp f) {D : d.ambient} (hD : D ∈ d.lieZero)
    (hssD : IsSS F D) :
    ∃ c, HasGermExpansionLie d.G d.lieZero d.bilin ψ (d.thetaFLie ψ f) D c := by
  have := d.muG_isHaarMeasure hW hV
  obtain ⟨μH, μ𝔥, m, hμH, h𝔥, hm, -⟩ := d.exists_JLie_transfer ψ hW hV
  obtain ⟨e, hen, -⟩ := d.gammaClass_equiv hW hV
  obtain ⟨μT, hμT, -⟩ := d.torusIntegralLie_toSO ψ hW hV e hen
  obtain ⟨θ, ⟨h1, h2, h3⟩, hqc, -⟩ :=
    luo_lie_geomExpansion_SO d.luoOf hW hV ψ d.muG μH μ𝔥 h𝔥 m hm μT hμT
      (f ∘ d.toSO.symm) (d.isScusp_toSO hf)
  have hθ : d.IsThetaFLie ψ f (θ ∘ d.toSO) := d.isThetaFLie_of_SO ψ hW hV hf h1 h2 h3
  have hreg := d.isThetaFLie_eqOn_regular ψ hθ (d.isThetaFLie_thetaFLie_of_exists ψ ⟨_, hθ⟩)
  obtain ⟨E, -, -, -, hrss, hj⟩ := d.exists_nilOrbitEquiv_toSOLin ψ hW hV hD hssD
    (formConst_ne_zero (Module.finrank F (Fin d.m → F))) (formConst_ne_zero (Module.finrank F d.V))
    (fun _ hY _ hZ => d.scaleForm_traceForm_toSOLin hY hZ)
  obtain ⟨c', hc'⟩ := hqc.2 (d.toSO ⟨D, hD⟩) (d.isSS_toSOLin hD hssD)
  exact ⟨_, d.hasGermExpansionLie_congr_regularSet ψ hreg hssD
    (d.hasGermExpansionLie_comp_toSO_of_nilOrbitEquiv ψ hD E hrss hj hc')⟩

/-- **A Lie germ vanishes where `θ` vanishes near the point** (uniqueness of the local expansion,
BP §4.1, §4.5, Lie-algebra case): if `θ = 0` on the regular elements of `𝔤⁰` in an open `U ∋ D`,
`D ∈ 𝔤⁰` semisimple, then `c_{θ,O}(D) = 0`.  (`θ` agrees on `𝔤⁰_reg(F)` with `1_{𝔤⁰ ∖ U} θ`, which
vanishes near `D` and so has the zero expansion at `D`; `germLie0_unique`.) -/
theorem germLie0_eq_zero_of_eqOn_zero_of_mem (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {U : Set d.ambient} (hU : IsOpen U) {θ : ↥d.lieZero → ℂ}
    (h0 : ∀ Z : ↥d.lieZero, (Z : d.ambient) ∈ U → IsRegularSS d.lieZero (Z : d.ambient) → θ Z = 0)
    {D : d.ambient} (hD : D ∈ d.lieZero) (hDU : D ∈ U) (hss : IsSS F D)
    (O : NilOrbit (lieGrpCentralizer d.G D) (lieCentralizer d.lieZero D)) :
    d.germLie0 ψ θ D O = 0 := by
  classical
  have := isTopologicalRing_of_moduleTopology F d.ambient
  let θ' : ↥d.lieZero → ℂ := fun Z => if (Z : d.ambient) ∈ U then 0 else θ Z
  have he : ∀ Z : ↥d.lieZero, IsRegularSS d.lieZero (Z : d.ambient) → θ Z = θ' Z := by
    intro Z hZ
    by_cases hZU : (Z : d.ambient) ∈ U
    · simp [θ', hZU, h0 Z hZU hZ]
    · simp [θ', hZU]
  rw [d.germLie0_congr_regularSet ψ he hss O]
  have hexp : HasGermExpansionLie d.G d.lieZero d.bilin ψ θ' D 0 := by
    have hc : Continuous fun Y : d.ambient => D + Y := continuous_const.add continuous_id
    refine ⟨by simp, (fun Y => D + Y) ⁻¹' U,
      hc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hDU),
      fun Y hY _ _ Z hZ => ?_⟩
    have hZU : (Z : d.ambient) ∈ U := by rw [hZ]; exact hY
    simp [θ', hZU]
  unfold germLie0 germLie
  split_ifs with hO h
  · exact d.germLie0_unique ψ hW hV θ' hD hss _ _ h.choose_spec hexp O hO
  · rfl
  · rfl

/-- **The orbits `O_{e^X}` and `O_X` have the same elements** for `X ∈ 𝔱⁰_♮(F)` with `(X, X)`
conjugate into a small neighbourhood of `0`, and `t = e^X ∈ GSpin(W)(F)`.  Near `0`, `e^X` and `X`
have the same commutant (`exists_nhds_commute_expA_conj_iff`) and `W'_t = ker X`
(`exists_nhds_fixedSub_eq_ker_adV`), so the recipes `OrbitSpec` at `t` and `OrbitSpecAt` at
`ker X` are the same condition; the nilpotent orbits of `𝔤_t = 𝔷 ⊕ 𝔤⁰_X` and of `𝔤⁰_X` correspond,
with the same elements and the same regular orbits (`exists_nilOrbitEquiv_of_le`,
`nilOrbitEquiv_mem_nilReg_iff`).  If an orbit satisfies the recipe it is unique
(`orbitSpecAt_orbit_unique`), so both choices are it; otherwise both are the zero orbit. -/
theorem exists_nhds_image_orbitChoice_eq_orbitChoiceLie :
    ∃ U ∈ 𝓝 (0 : d.ambient), ∀ (T : d.GammaTorus) (X : CliffordAlgebra d.QW),
      d.IsGammaEltLie T.1 X →
      (∃ g : ↥d.G, ∃ Y ∈ U,
        d.diagLie X = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)) →
      ∀ t : ↥(GSpin d.QW), ((t : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = expA F X →
      (Subtype.val '' nilOrbitSet (orbitChoice d t) : Set d.ambient) =
        Subtype.val '' nilOrbitSet (d.orbitChoiceLie X) := by
  classical
  obtain ⟨Uc, hUc, hcomm⟩ := exists_nhds_commute_expA_conj_iff F (A := d.ambient)
  obtain ⟨U₁, hU₁, hfix⟩ := d.exists_nhds_fixedSub_eq_ker_adV
  have hfst : Continuous (Prod.fst : d.ambient → CliffordAlgebra d.QW) :=
    IsModuleTopology.continuous_of_linearMap
      (LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
  refine ⟨Uc ∩ Prod.fst ⁻¹' U₁,
    inter_mem hUc (hfst.continuousAt.preimage_mem_nhds (by simpa using hU₁)),
    fun T X hX ⟨g, Y, hY, hXY⟩ t ht => ?_⟩
  have hX0 : X ∈ soSub d.QW := hX.1.1
  -- `y = diag t = e^{(X, X)}`
  have hy : (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (d.diagLie X) := by
    rw [coe_diag_eq_diagLie, ht, d.expA_diagLie (ht ▸ Units.ne_zero _)]
  have hyX : ∀ W : d.ambient, Commute W (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient) ↔
      Commute W (d.diagLie X) := by
    intro W
    rw [hy, hXY]
    exact hcomm (g : d.ambientˣ) Y hY.1 W
  -- `W'_t = ker X`
  have hXfst : X = (((d.fst g : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) *
      Y.1 * ((((d.fst g : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW) := by
    have e := congrArg Prod.fst hXY
    rw [show (d.diagLie X).1 = X from rfl] at e
    rw [e, Prod.fst_mul, Prod.fst_mul, val_fst]
    congr 1
  have hfixeq : fixedSub t = LinearMap.ker (adV d.QW X) :=
    (hfix (d.fst g) Y.1 hY.2 X hX0.1 hXfst t ht).2
  have hspec : ∀ Z : d.ambient,
      OrbitSpec d t Z ↔ d.OrbitSpecAt (LinearMap.ker (adV d.QW X)) Z := by
    intro Z
    unfold OrbitSpec OrbitSpecAt
    rw [hfixeq]
  -- the correspondence of nilpotent orbits
  set y : d.ambient := (((d.diag t : ↥d.G) : d.ambientˣ) : d.ambient) with hydef
  have hG : grpCentralizer d.G (d.diag t : d.ambientˣ) = lieGrpCentralizer d.G (d.diagLie X) :=
    grpCentralizer_eq_lieGrpCentralizer hyX
  have h𝔪 : lieCentralizer d.lieZero (d.diagLie X) = lieCentralizer d.lieZero y :=
    (lieCentralizer_eq_of_commute_iff hyX).symm
  have hsum := d.lieCentralizer_lie_eq_lieCenter_sup y
  have hdisj := d.disjoint_lieCenter_lieCentralizer_lieZero y
  have hcen : ∀ Z ∈ d.lieCenter, ∀ a : d.ambient, Commute Z a :=
    fun Z hZ a => d.commute_of_mem_lieCenter hZ a
  have hG𝔪 : ∀ g ∈ (grpCentralizer d.G (d.diag t : d.ambientˣ)),
      ∀ Y ∈ (lieCentralizer d.lieZero y),
      (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ (lieCentralizer d.lieZero y) :=
    fun g hg Y hY => conj_mem_lieCentralizer (fun g hg Y hY => d.conj_mem_lie0 ⟨g, hg⟩ hY) hg hY
  have hG𝔥 : ∀ g ∈ (grpCentralizer d.G (d.diag t : d.ambientˣ)), ∀ Y ∈ (lieCentralizer d.lie y),
      (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ (lieCentralizer d.lie y) :=
    fun g hg Y hY => conj_mem_lieCentralizer d.conj_mem_lie_of_mem hg hY
  have hle : (lieCentralizer d.lieZero y) ≤ (lieCentralizer d.lie y) := fun W hW => by
    have : W ∈ (lieCentralizer d.lie y).toSubmodule := by
      rw [hsum]; exact Submodule.mem_sup_right hW
    exact this
  have hnil : ∀ N ∈ (lieCentralizer d.lie y), IsNilpotent N → N ∈ (lieCentralizer d.lieZero y) :=
    fun N hN hn => by
      obtain ⟨hNl, hNy⟩ := mem_lieCentralizer.mp hN
      exact mem_lieCentralizer.mpr ⟨d.mem_lie0_of_isNilpotent hNl hn, hNy⟩
  obtain ⟨E, hE⟩ := exists_nilOrbitEquiv_of_le (G := (grpCentralizer d.G (d.diag t : d.ambientˣ)))
    hle hnil
  let C := nilOrbitCongr (G := lieGrpCentralizer d.G (d.diagLie X)) hG.symm h𝔪
  let Tq := C.trans E
  have hT : ∀ O₁, (Subtype.val '' nilOrbitSet (Tq O₁) : Set d.ambient) =
      Subtype.val '' nilOrbitSet O₁ := fun O₁ => by
    show (Subtype.val '' nilOrbitSet (E (C O₁)) : Set d.ambient) = _
    rw [hE, image_val_nilOrbitSet_nilOrbitCongr]
  have hTreg : ∀ O₁, Tq O₁ ∈ NilReg (grpCentralizer d.G (d.diag t : d.ambientˣ))
      (lieCentralizer d.lie y) ↔ O₁ ∈ NilReg _ _ := fun O₁ => by
    show E (C O₁) ∈ _ ↔ _
    rw [nilOrbitEquiv_mem_nilReg_iff hsum hdisj hcen hG𝔪 hG𝔥 E hE,
      nilOrbitCongr_mem_nilReg_iff]
  -- the two recipes correspond
  have hex : ∀ (O₁ : NilOrbit (lieGrpCentralizer d.G (d.diagLie X))
      (lieCentralizer d.lieZero (d.diagLie X))),
      (∃ Z ∈ nilOrbitSet (Tq O₁), OrbitSpec d t (Z : d.ambient)) ↔
        ∃ Z ∈ nilOrbitSet O₁, d.OrbitSpecAt (LinearMap.ker (adV d.QW X)) (Z : d.ambient) := by
    intro O₁
    constructor
    · rintro ⟨Z, hZ, hs⟩
      have hm : (Z : d.ambient) ∈ (Subtype.val '' nilOrbitSet (Tq O₁) : Set d.ambient) :=
        ⟨Z, hZ, rfl⟩
      rw [hT] at hm
      obtain ⟨Z', hZ', e⟩ := hm
      exact ⟨Z', hZ', by rw [e]; exact (hspec _).mp hs⟩
    · rintro ⟨Z, hZ, hs⟩
      have hm : (Z : d.ambient) ∈ (Subtype.val '' nilOrbitSet O₁ : Set d.ambient) := ⟨Z, hZ, rfl⟩
      rw [← hT] at hm
      obtain ⟨Z', hZ', e⟩ := hm
      exact ⟨Z', hZ', by rw [e]; exact (hspec _).mpr hs⟩
  have hcond : ∀ O₁, (Tq O₁ ∈ NilReg (grpCentralizer d.G (d.diag t : d.ambientˣ))
      (lieCentralizer d.lie y) ∧ ∃ Z ∈ nilOrbitSet (Tq O₁), OrbitSpec d t (Z : d.ambient)) ↔
      (O₁ ∈ NilReg _ _ ∧
        ∃ Z ∈ nilOrbitSet O₁, d.OrbitSpecAt (LinearMap.ker (adV d.QW X)) (Z : d.ambient)) :=
    fun O₁ => and_congr (hTreg O₁) (hex O₁)
  by_cases hL : ∃ O ∈ NilReg (lieGrpCentralizer d.G (d.diagLie X))
      (lieCentralizer d.lieZero (d.diagLie X)),
      ∃ Z ∈ nilOrbitSet O, d.OrbitSpecAt (LinearMap.ker (adV d.QW X)) (Z : d.ambient)
  · have hGr : ∃ O ∈ NilReg (grpCentralizer d.G (d.diag t : d.ambientˣ))
        (lieCentralizer d.lie y), ∃ Z ∈ nilOrbitSet O, OrbitSpec d t (Z : d.ambient) :=
      ⟨Tq hL.choose, (hcond _).mpr hL.choose_spec⟩
    have e1 : orbitChoice d t = hGr.choose := by
      unfold orbitChoice
      exact dite_eq_left_of_eq_true (eq_true hGr)
    have e2 : d.orbitChoiceLie X = hL.choose := by
      unfold orbitChoiceLie
      exact dite_eq_left_of_eq_true (eq_true hL)
    have hs : Tq.symm hGr.choose ∈ NilReg _ _ ∧ ∃ Z ∈ nilOrbitSet (Tq.symm hGr.choose),
        d.OrbitSpecAt (LinearMap.ker (adV d.QW X)) (Z : d.ambient) :=
      (hcond _).mp (by rw [Tq.apply_symm_apply]; exact hGr.choose_spec)
    have hu : Tq.symm hGr.choose = hL.choose :=
      d.orbitSpecAt_orbit_unique T hX _ _ hs.1 hL.choose_spec.1 hs.2 hL.choose_spec.2
    rw [e1, e2, ← hu, ← hT (Tq.symm hGr.choose), Tq.apply_symm_apply]
  · have hGr : ¬ ∃ O ∈ NilReg (grpCentralizer d.G (d.diag t : d.ambientˣ))
        (lieCentralizer d.lie y), ∃ Z ∈ nilOrbitSet O, OrbitSpec d t (Z : d.ambient) := by
      rintro ⟨O, hO⟩
      exact hL ⟨Tq.symm O, (hcond _).mp (by rw [Tq.apply_symm_apply]; exact hO)⟩
    have e1 : orbitChoice d t = Quotient.mk (nilSetoid _ _)
        ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩ := by
      unfold orbitChoice
      exact dite_eq_right_of_eq_false (eq_false hGr)
    have e2 : d.orbitChoiceLie X = Quotient.mk (nilSetoid _ _)
        ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩ := by
      unfold orbitChoiceLie
      exact dite_eq_right_of_eq_false (eq_false hL)
    rw [e1, e2]
    set O₀ : NilOrbit (lieGrpCentralizer d.G (d.diagLie X))
      (lieCentralizer d.lieZero (d.diagLie X)) :=
      Quotient.mk (nilSetoid _ _) ⟨0, LieSubalgebra.zero_mem _, IsNilpotent.zero⟩
    have h0 : (0 : d.ambient) ∈ (Subtype.val '' nilOrbitSet (Tq O₀) : Set d.ambient) := by
      rw [hT, image_val_nilOrbitSet]
      exact ⟨⟨LieSubalgebra.zero_mem _, IsNilpotent.zero⟩, rfl⟩
    rw [image_val_nilOrbitSet] at h0
    obtain ⟨_, h0⟩ := h0
    rw [h0, hT]

end GGPData

end GSpinGGP
