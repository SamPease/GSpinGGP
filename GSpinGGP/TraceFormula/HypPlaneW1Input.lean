/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HypPlaneQuot
import GSpinGGP.TraceFormula.W1InputLie

/-!
# The data of Waldspurger 2010 §7.2 matched with `G(F)` when `W` is a hyperbolic plane

When `W` is a hyperbolic plane, `G(F)/A_G(F) ≅ SO(V)(F)` (`exists_continuousMulEquiv_toSOV`) and
this isomorphism carries `H(F)/A_{G,H}(F)` onto `U(F)SO(W)(F)` (`map_H_toSOV`).  The measures of
Waldspurger 2010 §7.2 (`W1Input`) can therefore be chosen as the push-forwards of the measures used
for `J` (Thesis §7.1):

* `exists_continuousMulEquiv_HmodAGH_UHbar`: `H(F)/A_{G,H}(F) ≅ U(F)SO(W)(F)` as topological
  groups, compatibly with `G(F)/A_G(F) ≅ SO(V)(F)`;
* `exists_w1Input_of_hypW`: a `W1Input` whose Haar measure on `SO(V)(F)` is the push-forward of
  `measGmodAG`, whose measure on `U(F)SO(W)(F)` is the push-forward of the Haar measure of
  `H(F)/A_{G,H}(F)` used in `K(f, ·)`, whose quotient measure on `U(F)SO(W)(F)\SO(V)(F)` is the
  push-forward of `weilMeasureHG`, and with `ξ_i = 1` (the character of `J`, through the basis of
  `luoOf`).

These are the measures for which the descent of `J` to `(SO(V), SO(W))` has no constant
(Thesis §12.4; Waldspurger 2010 §7.2, §7.9).
-/

noncomputable section

open MeasureTheory Topology Filter

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- `toSOV` maps `H(F)` into `U(F)SO(W)(F)` (`map_H_toSOV`). -/
theorem toSOV_mem_UHbar (h : ↥d.H) : d.toSOV (h : ↥d.G) ∈ d.luoOf.UHbar := by
  rw [← d.map_H_toSOV]; exact ⟨h, h.2, rfl⟩

/-- `toSOV` is constant on `A_G(F)`-cosets when `W` is a hyperbolic plane. -/
theorem toSOV_out_mk_of_hypW (hW : IsHypPlane d.QW) (g : ↥d.G) :
    d.toSOV (Quotient.out (QuotientGroup.mk g : d.GmodAG)) = d.toSOV g := by
  obtain ⟨⟨a, ha⟩, he⟩ := QuotientGroup.mk_out_eq_mul d.AG g
  rw [he, map_mul, (d.toSOV_eq_one_iff hW).2 ha, mul_one]

/-- **`H(F)/A_{G,H}(F) ≅ U(F)SO(W)(F)` as topological groups when `W` is a hyperbolic plane**,
compatibly with an isomorphism `e : G(F)/A_G(F) ≅ SO(V)(F)` given by `toSOV`: the restriction of
`toSOV` to `H(F)` has image `U(F)SO(W)(F)` (`map_H_toSOV`) and kernel
`H(F) ∩ A_G(F) = A_{G,H}(F)` (`toSOV_eq_one_iff`, `AG_inf_H`); the induced bijection is open by
the open mapping theorem. -/
theorem exists_continuousMulEquiv_HmodAGH_UHbar (hW : IsHypPlane d.QW)
    (e : d.GmodAG ≃ₜ* ↥d.luoOf.SOV) (he : ⇑e = fun x : d.GmodAG => d.toSOV (Quotient.out x)) :
    ∃ j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar, ∀ q : d.HmodAGH,
      ((j q : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = e (d.toGmodAG q) := by
  let φ0 : ↥d.H →* ↥d.luoOf.UHbar :=
    (d.toSOV.comp d.H.subtype).codRestrict d.luoOf.UHbar fun h => d.toSOV_mem_UHbar h
  have hker : d.AGHinH ≤ φ0.ker := fun h hh => by
    rw [MonoidHom.mem_ker]
    exact Subtype.ext ((d.toSOV_eq_one_iff hW).2 (d.AGH_le_AG (Subgroup.mem_subgroupOf.mp hh)))
  let φ : d.HmodAGH →* ↥d.luoOf.UHbar := QuotientGroup.lift d.AGHinH φ0 hker
  have hφ : ∀ h : ↥d.H, φ (QuotientGroup.mk h) = φ0 h := fun _ => rfl
  have hcont0 : Continuous φ0 :=
    (d.continuous_toSOV.comp continuous_subtypeVal).subtype_mk _
  have hcont : Continuous φ :=
    (QuotientGroup.isQuotientMap_mk d.AGHinH).continuous_iff.mpr hcont0
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with | H h => ?_
    rw [hφ] at hx
    have h1 : d.toSOV (h : ↥d.G) = 1 := congrArg Subtype.val hx
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, ← d.AG_inf_H]
    exact ⟨(d.toSOV_eq_one_iff hW).1 h1, h.2⟩
  have hsurj : Function.Surjective φ := fun y => by
    have hy : (y : ↥d.luoOf.SOV) ∈ d.H.map d.toSOV := by rw [d.map_H_toSOV]; exact y.2
    obtain ⟨g, hg, hgy⟩ := hy
    exact ⟨QuotientGroup.mk ⟨g, hg⟩, Subtype.ext hgy⟩
  have hopen : IsOpenMap φ := φ.isOpenMap_of_sigmaCompact hsurj hcont
  let eM : d.HmodAGH ≃* ↥d.luoOf.UHbar := MulEquiv.ofBijective φ ⟨hinj, hsurj⟩
  let h : d.HmodAGH ≃ₜ ↥d.luoOf.UHbar := eM.toEquiv.toHomeomorphOfContinuousOpen hcont hopen
  refine ⟨{ eM with continuous_toFun := hcont, continuous_invFun := h.symm.continuous },
    fun q => ?_⟩
  induction q using QuotientGroup.induction_on with | H h => ?_
  show d.toSOV (h : ↥d.G) = e (d.toGmodAG (QuotientGroup.mk h))
  rw [toGmodAG_mk, he]
  exact (d.toSOV_out_mk_of_hypW hW _).symm

/-- The isomorphism `H(F)/A_{G,H}(F) ≅ U(F)SO(W)(F)` induced by `P` (`W` a hyperbolic plane). -/
theorem exists_continuousMulEquiv_HmodAGH_UHbar_toSOV (hW : IsHypPlane d.QW) :
    ∃ j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar, ∀ h : ↥d.H,
      ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G) := by
  obtain ⟨eG, heG⟩ := d.exists_continuousMulEquiv_toSOV hW
  obtain ⟨j, hj0⟩ := d.exists_continuousMulEquiv_HmodAGH_UHbar hW eG heG
  refine ⟨j, fun h => ?_⟩
  rw [hj0, toGmodAG_mk, heG]
  exact d.toSOV_out_mk_of_hypW hW _

/-- **A `W1Input` matched with the measures of `J` when `W` is a hyperbolic plane** (Waldspurger
2010 §7.2; Thesis §7.1, §12.4).  There are data `I` of Waldspurger 2010 §7.2 for `d.luoOf`, an
isomorphism of topological groups `j : H(F)/A_{G,H}(F) ≅ U(F)SO(W)(F)` induced by `toSOV`, and a
homeomorphism `E : H(F)\G(F)/A_G(F) ≅ U(F)SO(W)(F)\SO(V)(F)`, such that
* `ξ_i = 1` for all `i`;
* the Haar measure `μG` on `SO(V)(F)` is the push-forward of `measGmodAG` under
  `G(F)/A_G(F) ≅ SO(V)(F)`;
* the Haar measure `μUH` on `U(F)SO(W)(F)` is the push-forward under `j` of the Haar measure of
  `H(F)/A_{G,H}(F)` used in `K(f, ·)`;
* the quotient measure `m` is the push-forward under `E` of `weilMeasureHG`;
* for every left `U(F)SO(W)(F)`-invariant function `K` on `SO(V)(F)`, `K` at the representative
  of `E q` is `K` at `toSOV` of the representative of `q`.
Construction: the lattice data (`exists_lattice_data`); `μU` Haar and `μH` the multiple of a Haar
measure for which `d(uh) = du dh` (`exists_haar_UHbar_prod` and uniqueness of Haar measure);
`m` by transport of the Weil formula (`IsWeilMeasure.map`); `μ𝔥`, `μ𝔲` through `exp`
(`exists_isAddHaarMeasure_soW_eq_expA_image`, `exists_isAddHaarMeasure_lieU_eq_expA_image`);
`ν(T) dY` (`exists_muT_of_isHypPlane`). -/
theorem exists_w1Input_of_hypW (ψ : NontrivialAddChar F) (hW : IsHypPlane d.QW) :
    ∃ (I : d.luoOf.W1Input ψ) (j : d.HmodAGH ≃ₜ* ↥d.luoOf.UHbar)
      (E : d.HGQuot ≃ₜ CosetSpace d.luoOf.UHbar.subtype),
      I.ξc = (fun _ => 1) ∧
      I.μG = Measure.map (fun x : d.GmodAG => d.toSOV (Quotient.out x)) d.measGmodAG ∧
      (∀ h : ↥d.H,
        ((j (QuotientGroup.mk h) : ↥d.luoOf.UHbar) : ↥d.luoOf.SOV) = d.toSOV (h : ↥d.G)) ∧
      I.μUH = Measure.map j Measure.haar ∧
      I.m = Measure.map E d.weilMeasureHG ∧
      ∀ K : ↥d.luoOf.SOV → ℂ, (∀ s ∈ d.luoOf.UHbar, ∀ x, K (s * x) = K x) →
        ∀ q, K (CosetSpace.out d.luoOf.UHbar.subtype (E q)) = K (d.toSOV (d.repHG q)) := by
  obtain ⟨e, he⟩ := d.exists_continuousMulEquiv_toSOV hW
  obtain ⟨j, hj⟩ := d.exists_continuousMulEquiv_HmodAGH_UHbar hW e he
  have hcomp : ∀ s, d.luoOf.UHbar.subtype (j s) = e (d.toGmodAG s) := hj
  set E := CosetSpace.mapHomeomorph d.toGmodAG d.luoOf.UHbar.subtype j.toMulEquiv e hcomp
  have hR := d.isMulRightInvariant_haar_HmodAGH
  have hm := IsWeilMeasure.map (ι := d.toGmodAG) (ι' := d.luoOf.UHbar.subtype)
    d.weilMeasureHG_spec j e hcomp
  have hμG : d.measGmodAG.map e =
      Measure.map (fun x : d.GmodAG => d.toSOV (Quotient.out x)) d.measGmodAG := by
    rw [← he]
  -- the Haar measures on `U(F)`, `H(F)` and `U(F)SO(W)(F)` with `d(uh) = du dh`
  set μUH : Measure ↥d.luoOf.UHbar := (Measure.haar : Measure d.HmodAGH).map j
  obtain ⟨μUH₁, hμUH₁, hprod₁⟩ := d.luoOf.exists_haar_UHbar_prod
    (Measure.haar : Measure ↥d.luoOf.Ubar) (Measure.haar : Measure ↥d.luoOf.Hbar')
  have := hμUH₁
  set c : NNReal := Measure.haarScalarFactor μUH μUH₁
  have hc : μUH = c • μUH₁ := Measure.isMulLeftInvariant_eq_smul μUH μUH₁
  have hc0 : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure μUH μUH₁).ne'
  set μH : Measure ↥d.luoOf.Hbar' := (c : ENNReal) • Measure.haar
  have hμH : μH.IsHaarMeasure :=
    Measure.IsHaarMeasure.smul _ (by simpa using hc0) ENNReal.coe_ne_top
  have hprod : ∀ φ : ↥d.luoOf.UHbar → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ x, φ x ∂μUH = ∫ u, ∫ h, φ (Subgroup.inclusion d.luoOf.Ubar_le_UHbar u *
        Subgroup.inclusion d.luoOf.Hbar'_le_UHbar h) ∂μH ∂(Measure.haar : Measure ↥d.luoOf.Ubar) := by
    intro φ hφ hφc
    rw [hc, integral_smul_nnreal_measure, hprod₁ φ hφ hφc, NNReal.smul_def, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [μH]
    rw [integral_smul_measure, ENNReal.coe_toReal]
  obtain ⟨μ𝔥, hμ𝔥⟩ := d.luoOf.exists_isAddHaarMeasure_soW_eq_expA_image μH
  obtain ⟨μ𝔲, hμ𝔲⟩ := d.luoOf.exists_isAddHaarMeasure_lieU_eq_expA_image
    (Measure.haar : Measure ↥d.luoOf.Ubar)
  obtain ⟨ϖ, R0, cZ, hϖ, hR0, hcZ, hRl⟩ := d.luoOf.exists_lattice_data
  obtain ⟨μT, hμT⟩ := d.luoOf.exists_muT_of_isHypPlane hW
  let I : d.luoOf.W1Input ψ := {
    ξc := fun _ => 1
    ξc_ne := fun _ => one_ne_zero
    ϖ := ϖ
    hϖ := hϖ
    R0 := R0
    hR0 := hR0
    cZ := cZ
    cZ_ne := hcZ
    hR := hRl
    μG := d.measGmodAG.map e
    μG_haar := inferInstance
    μU := Measure.haar
    μU_haar := inferInstance
    μH := μH
    μH_haar := hμH
    μUH := μUH
    μUH_haar := inferInstance
    μUH_prod := hprod
    m := d.weilMeasureHG.map E
    hm := hm
    μ𝔥 := μ𝔥
    h𝔥 := hμ𝔥
    μ𝔲 := μ𝔲
    h𝔲 := hμ𝔲
    μT := μT
    hμT := hμT }
  refine ⟨I, j, E, rfl, hμG, fun h => ?_, rfl, rfl, fun K hK q => ?_⟩
  · rw [hj, toGmodAG_mk, he]
    exact d.toSOV_out_mk_of_hypW hW _
  · obtain ⟨s, hs⟩ := CosetSpace.exists_out_mapHomeomorph j.toMulEquiv e hcomp q
    rw [hs, map_mul, ← hcomp]
    exact (hK _ (j s).2 _).trans (by rw [he]; rfl)

end GGPData

end GSpinGGP
