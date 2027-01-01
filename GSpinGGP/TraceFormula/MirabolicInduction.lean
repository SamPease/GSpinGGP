/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.EmptyFlag
import GSpinGGP.GGP.GLLiftLevi
import GSpinGGP.GGP.OuterTensorComap
import GSpinGGP.TraceFormula.MirabolicComparison
import GSpinGGP.TraceFormula.MirabolicExpansion
import GSpinGGP.TraceFormula.MirabolicOpen

/-!
# The comparison for the mirabolic triple

Let `d` be a GGP datum for `(W̃, Ṽ)` and `d.auxData` the pair `(Ṽ, V₁)` of codimension one (Thesis
§9.3; Beuzart-Plessis, Astérisque 418, §7.4).  Let `Q̄` be the stabilizer of the isotropic subspace
`Z'` of `V₁` in `GSpin(Ṽ) × GSpin(V₁)`, given by a flag `F_V` of length at most `1` with
`F_V.top = Z'` and a flag `F_W` with `F_W.top = 0`.  Its Levi quotient is `GL(Z') × G̃(F)`.

* `GGPData.mirabolicComparison`: for `σ = μ ⊠ π` with `μ` irreducible tempered and `π` tempered,
  `𝓛_{i(σ)} ≠ 0 ⇔ 𝓛_π ≠ 0`, if `H Q̄` is open.  It is the first step of the proof of Thesis
  Prop. 9.3.7 (Beuzart-Plessis, Prop. 7.4.1, pp. 172–180, first case): codimension one and
  `(a, b) = (0, 1)`, for the pair `(Ṽ, V₁)`;
* `GGPData.lpiNeZero_parInd_iff_of_isOuterTensor`: the same without the hypotheses that `H Q̄` is
  open and that `σ` is tempered, which always hold here.

The steps, for the form `𝓛_σ` on `σ` and the integral `𝒫²` over the stabilizer of `Z'` in
`GSpin(Ṽ)`:

* `GGPData.LpiNeZero_parInd_iff_Lsigma`: `𝓛_{i(σ)} ≠ 0 ⇔ 𝓛_σ ≠ 0`;
* `GGPData.exists_Lsigma_ne_zero_iff_tensor`: `𝓛_σ ≠ 0` can be tested on tensors `w ⊗ v`;
* `GGPData.exists_Lsigma_eq_mirabolicIntegral`: on tensors, `𝓛_σ = c 𝒫²` with `c > 0`.  The change
  of variables is `y ↦ (y, y)` (`GGPData.exists_auxStab_equiv_HQ`, `GGPData.exists_auxBar_equiv_HQ`)
  and the identification of the Levi quotient (`GGPData.exists_isMirabolicLeviMap`);
* `GGPData.integrable_mirabolicIntegral_matCoeff`: `𝒫²` converges on the coefficients of `π`;
* `GGPData.exists_Lsigma_ne_zero_iff`: `𝓛_σ ≠ 0 ⇔ 𝓛_π ≠ 0`, by `𝒫² ≠ 0 ⇔ 𝓛_π ≠ 0`
  (`GGPData.exists_mirabolicIntegral_ne_zero_iff`).

`GGPData.exists_mirabolicIntegral_ne_zero_iff_of_isOpen` is the last equivalence without a
hypothesis on convergence, if `H Q̄` is open.

That `H Q̄` is open is a hypothesis of `GGPData.mirabolicComparison`, and of the steps which use the
convergence of `𝓛_σ`, as in the statement `GGPData.MirabolicComparison`.
It holds for this `Q̄`, since `Z' ∩ Ṽ` is a hyperplane of `Z'`
(Beuzart-Plessis, p. 174), and is proved in `GGPData.isOpen_auxData_H_mul_whittB`
(`GSpinGGP/TraceFormula/MirabolicOpen.lean`).  So it is not a hypothesis of
`GGPData.lpiNeZero_parInd_iff_of_isOuterTensor` and
`GGPData.exists_mirabolicIntegral_matCoeff_ne_zero_iff`.

**Three cases.**  The group theory and the change of variables (up to
`GGPData.exists_Lsigma_eq_mirabolicIntegral`) hold over every local field.  The rest is for
non-archimedean `F`, where smooth vectors are those fixed by an open subgroup.  Over `ℝ` and `ℂ` the
passage from tensors to all smooth vectors of `σ` uses the continuity of `𝓛_σ` in the Fréchet
topology in place of the bound `GGPData.exists_norm_Lsigma_le` on the vectors fixed by an open
subgroup.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology TauCeti Matrix
open scoped ComplexConjugate InnerProductSpace ENNReal Pointwise

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F]

section AnyLocalField

variable [LocalField F] {d : GGPData F}

/-! ## 1. The group `H_Q̄` -/

/-- `(y, y)` in `GSpin(Ṽ) × GSpin(V₁)`. -/
private theorem diag_eq_pair (y : GSpin d.QV) :
    d.auxData.diag (GSpin.map d.auxIso.toIsometry d.nondeg_QV y) =
      d.auxData.pair (GSpin.map d.auxIso.toIsometry d.nondeg_QV y, d.auxMap y) :=
  congrArg (fun z => d.auxData.pair (_, z))
    (GSpin.map_comp (QuadraticMap.Isometry.inl d.auxData.QW d.auxData.QZ) d.auxIso.toIsometry
      d.nondeg_QV d.auxData.nondeg y).symm

/-- `(y, y)` stabilizes `Z'` iff `y` does. -/
private theorem diag_mem_whittB_iff {FW : IsotropicFlag d.auxData.QW}
    {FV : IsotropicFlag d.auxData.QV} (hW : FW.top = ⊥) (hlen : FV.len ≤ 1)
    (hV : FV.top = Submodule.span F (Set.range d.auxE)) (y : GSpin d.QV) :
    d.auxData.diag (GSpin.map d.auxIso.toIsometry d.nondeg_QV y) ∈ d.auxData.whittB FW FV ↔
      y ∈ d.auxStab := by
  have h : d.auxMap y ∈ flagStab FV ↔ y ∈ d.auxStab :=
    (mem_flagStab_iff_of_len_le_one hlen hV).trans (mem_flagStab_iff_of_len_le_one
      d.isHypFrame_aux.stepFlag_len d.isHypFrame_aux.stepFlag_top).symm
  rw [diag_eq_pair, ← h]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  change _ ∈ flagStab FW
  rw [flagStab_eq_top_of_len_eq_zero FW (FW.len_eq_zero_iff.2 hW)]
  trivial

/-- **`H_Q̄ ≅ H ∩ Q̄`**: `y ↦ (y, y)` is an isomorphism of topological groups from the stabilizer
`auxStab` of `Z'` in `GSpin(Ṽ)` to the subgroup `H ∩ Q̄` of `GSpin(Ṽ) × GSpin(V₁)`.
Unified: every local field. -/
theorem exists_auxStab_equiv_HQ {FW : IsotropicFlag d.auxData.QW}
    {FV : IsotropicFlag d.auxData.QV} (hW : FW.top = ⊥) (hlen : FV.len ≤ 1)
    (hV : FV.top = Submodule.span F (Set.range d.auxE)) :
    ∃ k : ↥d.auxStab ≃ₜ* ↥(d.auxData.HQ FW FV), ∀ y : ↥d.auxStab, (k y : ↥d.auxData.G) =
      d.auxData.diag (GSpin.map d.auxIso.toIsometry d.nondeg_QV y) := by
  have hm := fun y => (diag_mem_whittB_iff hW hlen hV y)
  let i := GSpin.mapEquiv d.nondeg_QV d.auxData.nondeg d.auxIso
  have hinv : ∀ s : ↥(d.auxData.HQ FW FV),
      d.auxData.diag (i (i.symm (d.auxData.fst s))) = s := fun s => by
    rw [i.apply_symm_apply]
    exact (d.auxData.eq_diag_fst_of_r_eq_zero rfl s.2.1).symm
  have hdiag : Continuous fun y : GSpin d.QV =>
      d.auxData.diag (GSpin.map d.auxIso.toIsometry d.nondeg_QV y) := by
    simp only [diag_eq_pair]
    exact d.auxData.continuous_pair.comp ((GSpin.continuous_map _ _).prodMk
      (GSpin.continuous_map d.auxEmb d.nondeg_QV))
  exact ⟨{
    toFun := fun y => ⟨d.auxData.diag (i y), d.auxData.diag_mem_H _, (hm y).2 y.2⟩
    invFun := fun s => ⟨i.symm (d.auxData.fst s), (hm _).1 (by
      change d.auxData.diag (i (i.symm (d.auxData.fst s))) ∈ _
      rw [hinv]; exact s.2.2)⟩
    left_inv := fun y => Subtype.ext (i.symm_apply_apply _)
    right_inv := fun s => Subtype.ext (hinv s)
    map_mul' := fun x y => Subtype.ext (by
      change d.auxData.diag (i (x * y)) = d.auxData.diag (i x) * d.auxData.diag (i y)
      rw [map_mul, map_mul])
    continuous_toFun := (hdiag.comp continuous_subtypeVal).subtype_mk _
    continuous_invFun := ((GSpin.continuous_map d.auxIso.symm.toIsometry d.auxData.nondeg).comp
      (d.auxData.continuous_fst.comp continuous_subtypeVal)).subtype_mk _ }, fun _ => rfl⟩

/-- Under `y ↦ (y, y)` the scalars correspond to `A_{G,H}`. -/
private theorem diag_mem_AGH_iff (y : ↥d.auxStab) :
    d.auxData.diag (GSpin.map d.auxIso.toIsometry d.nondeg_QV y) ∈ d.auxData.AGH ↔
      y ∈ d.auxCent := by
  let i := GSpin.mapEquiv d.nondeg_QV d.auxData.nondeg d.auxIso
  have hc : ∀ c, i (scalarGSpin d.QV c) = scalarGSpin d.auxData.QW c :=
    map_scalarGSpin d.auxIso.toIsometry d.nondeg_QV
  refine ⟨fun ⟨c, hy⟩ => ⟨c, i.injective ?_⟩, fun ⟨c, hy⟩ => ⟨c, ?_⟩⟩
  · exact (hc c).trans (congrArg d.auxData.fst hy)
  · change d.auxData.diag (scalarGSpin d.auxData.QW c) = d.auxData.diag (i y)
    rw [← hc]
    exact congrArg (fun z => d.auxData.diag (i z)) hy

/-- **`H_Q̄/F^× ≅ H_Q̄/A_{G,H}`**: the stabilizer `auxStab` of `Z'` in `GSpin(Ṽ)`, modulo scalars,
against the subgroup `H ∩ Q̄` of `GSpin(Ṽ) × GSpin(V₁)`, by `y ↦ (y, y)`.
Unified: every local field. -/
theorem exists_auxBar_equiv_HQ {FW : IsotropicFlag d.auxData.QW} {FV : IsotropicFlag d.auxData.QV}
    (hW : FW.top = ⊥) (hlen : FV.len ≤ 1)
    (hV : FV.top = Submodule.span F (Set.range d.auxE)) :
    ∃ e : d.auxBar ≃ₜ* (↥(d.auxData.HQ FW FV) ⧸ d.auxData.AGHinHQ FW FV),
      ∀ (y : ↥d.auxStab) (s : ↥(d.auxData.HQ FW FV)),
        (s : ↥d.auxData.G) = d.auxData.diag (GSpin.map d.auxIso.toIsometry d.nondeg_QV y) →
          e (QuotientGroup.mk y) = QuotientGroup.mk s := by
  obtain ⟨k, hk⟩ := exists_auxStab_equiv_HQ hW hlen hV
  obtain ⟨e, he⟩ := exists_continuousMulEquiv_of_isOpenQuotientMap
    (f := QuotientGroup.mk' d.auxCent)
    (g := (QuotientGroup.mk' (d.auxData.AGHinHQ FW FV)).comp k.toMulEquiv.toMonoidHom)
    QuotientGroup.isOpenQuotientMap_mk
    (QuotientGroup.isOpenQuotientMap_mk.comp k.toHomeomorph.isOpenQuotientMap) fun y => by
      refine (QuotientGroup.eq_one_iff y).trans (Iff.trans ?_
        (QuotientGroup.eq_one_iff (N := d.auxData.AGHinHQ FW FV) (k y)).symm)
      rw [Subgroup.mem_subgroupOf, hk]
      exact (diag_mem_AGH_iff y).symm
  exact ⟨e, fun y s hs => (he y).trans (congrArg QuotientGroup.mk (Subtype.ext
    ((hk y).trans hs.symm)))⟩

/-! ## 2. The Levi quotient -/

/-- **`GL(Z') × G̃ ≅ P/U` as topological groups**, for the parabolic subgroup of
`GSpin(Ṽ) × GSpin(V₁)` stabilizing `Z'`.  Unified: every local field. -/
theorem exists_isMirabolicLeviMap {FW : IsotropicFlag d.auxData.QW}
    {FV : IsotropicFlag d.auxData.QV} (hW : FW.top = ⊥) (hlen : FV.len ≤ 1)
    (hV : FV.top = Submodule.span F (Set.range d.auxE)) :
    ∃ j : (GL (Fin (d.r + 1)) F × ↥d.G) ≃ₜ* d.auxData.LeviQuot FW FV,
      IsMirabolicLeviMap (j.toMulEquiv.toMonoidHom) := by
  have hr : LinearMap.range d.auxIso.toIsometry.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.2 d.auxIso.toLinearEquiv.surjective
  have h0 : IsHypFrame d.auxData.QW (LinearMap.range d.auxIso.toIsometry.toLinearMap)
      (Fin.elim0 : Fin 0 → _) Fin.elim0 :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun v => by
      rw [hr]; exact ⟨fun _ i => i.elim0, fun _ => trivial⟩⟩
  obtain ⟨Θ, hΘ⟩ := d.auxData.exists_leviQuot_equiv
    ((FW.len_eq_zero_iff.2 hW).trans_le zero_le_one) hlen d.nondeg_QV d.nondeg h0
    d.isHypFrame_aux (hW.trans (by simp)) hV
  let i : (GL (Fin (d.r + 1)) F × ↥d.G) ≃ₜ*
      (GL (Fin 0) F × GSpin d.QV) × (GL (Fin (d.r + 1)) F × GSpin d.QW) :=
    { toFun := fun x => ((1, d.snd x.2), (x.1, d.fst x.2))
      invFun := fun x => (x.2.1, d.pair (x.2.2, x.1.2))
      left_inv := fun x => Prod.ext rfl (d.pair_fst_snd x.2)
      right_inv := fun x => Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl
      map_mul' := fun x y => by simp
      continuous_toFun := (continuous_const.prodMk
          (d.continuous_snd.comp _root_.continuous_snd)).prodMk
        (_root_.continuous_fst.prodMk (d.continuous_fst.comp _root_.continuous_snd))
      continuous_invFun := _root_.continuous_snd.fst.prodMk
        (d.continuous_pair.comp (_root_.continuous_snd.snd.prodMk _root_.continuous_fst.snd)) }
  refine ⟨i.trans Θ, fun A g => ?_⟩
  obtain ⟨p, hp, h⟩ := hΘ (1, d.snd g) (A, d.fst g)
  refine ⟨p, hp.trans ?_, h⟩
  rw [glLeviHom_apply _ _ h0, map_one, one_mul]

/-- `IsMirabolicLeviMap` determines the map, so it is the homeomorphism of
`exists_isMirabolicLeviMap`.  Unified: every local field. -/
theorem IsMirabolicLeviMap.isHomeomorph {FW : IsotropicFlag d.auxData.QW}
    {FV : IsotropicFlag d.auxData.QV} (hW : FW.top = ⊥) (hlen : FV.len ≤ 1)
    (hV : FV.top = Submodule.span F (Set.range d.auxE))
    {j : GL (Fin (d.r + 1)) F × ↥d.G →* d.auxData.LeviQuot FW FV} (hj : IsMirabolicLeviMap j) :
    IsHomeomorph j := by
  obtain ⟨j₀, h₀⟩ := exists_isMirabolicLeviMap hW hlen hV
  have h : (j₀ : _ → _) = j := funext fun ⟨A, g⟩ => by
    obtain ⟨p, hp, hpj⟩ := h₀ A g
    obtain ⟨p', hp', hpj'⟩ := hj A g
    exact hpj.trans ((congrArg QuotientGroup.mk (Subtype.ext (hp.trans hp'.symm))).trans hpj'.symm)
  exact h ▸ j₀.toHomeomorph.isHomeomorph

/-- **`(y, y) ∈ H_Q̄` has the class of `(p(y), (q(y), y))`**, where `auxProj y = (p(y), q(y))`: it
differs from the representative `(y, (p(y), q(y)))` by an element of the unipotent radical.
Unified: every local field. -/
theorem IsMirabolicLeviMap.mk_eq {FW : IsotropicFlag d.auxData.QW}
    {FV : IsotropicFlag d.auxData.QV} (hV : FV.top = Submodule.span F (Set.range d.auxE))
    {j : GL (Fin (d.r + 1)) F × ↥d.G →* d.auxData.LeviQuot FW FV} (hj : IsMirabolicLeviMap j)
    (y : ↥d.auxStab) (p : ↥(d.auxData.whittB FW FV))
    (hp : (p : ↥d.auxData.G) = d.auxData.diag (GSpin.map d.auxIso.toIsometry d.nondeg_QV y)) :
    (QuotientGroup.mk p : d.auxData.LeviQuot FW FV) = j ((d.auxProj y).1, d.auxToG y) := by
  obtain ⟨p', hp', h⟩ := hj (d.auxProj y).1 (d.auxToG y)
  rw [h]
  have hu := d.auxProj_eq_iff.1 (rfl : d.auxProj y = _)
  have hu' : (glLeviHom d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux (d.auxProj y))⁻¹ *
      d.auxMap y ∈ flagUnip FV := mem_flagUnip_of_top_eq
    (d.isHypFrame_aux.stepFlag_top.trans hV.symm) hu fun v hv =>
      specP_eq_self_of_mem_flagUnipSO d.isHypFrame_aux.stepFlag_len
        (flagUnip_le_flagUnipSO _ hu) hv
  refine (QuotientGroup.eq.2 ?_).symm
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, hp, hp', diag_eq_pair,
    ← map_inv, ← map_mul]
  refine ⟨?_, hu'⟩
  change (GSpin.map d.auxIso.toIsometry d.nondeg_QV y)⁻¹ *
    GSpin.map d.auxIso.toIsometry d.nondeg_QV y ∈ flagUnip FW
  rw [inv_mul_cancel]
  exact one_mem _

/-! ## 3. The change of variables -/

variable {D : d.auxData.ParIndData} {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} {π : UnitaryRep ↥d.G}

/-- **The integrands of `𝓛_σ` and `𝒫²` correspond** under `y ↦ (y, y)`, for vectors `x, x'` of `σ`,
`w, w'` of `μ` and `v, v'` of `π` whose coefficients are related by
`(x, σ(y, y)x') = (w, μ(p(y))w') (v, π(q(y), y)v')`. -/
private theorem Lsigma_integrand_equiv (hW : D.FW.top = ⊥) (hlen : D.FV.len ≤ 1)
    (hV : D.FV.top = Submodule.span F (Set.range d.auxE))
    {e : d.auxBar ≃ₜ* (↥(d.auxData.HQ D.FW D.FV) ⧸ d.auxData.AGHinHQ D.FW D.FV)}
    (he : ∀ (y : ↥d.auxStab) (s : ↥(d.auxData.HQ D.FW D.FV)),
      (s : ↥d.auxData.G) = d.auxData.diag (GSpin.map d.auxIso.toIsometry d.nondeg_QV y) →
        e (QuotientGroup.mk y) = QuotientGroup.mk s)
    {x x' : D.σ.H} {w w' : μ.H} {v v' : π.H}
    (hc : ∀ (y : ↥d.auxStab) (p : ↥D.P),
      (p : ↥d.auxData.G) = d.auxData.diag (GSpin.map d.auxIso.toIsometry d.nondeg_QV y) →
        ⟪D.σ.ρ (QuotientGroup.mk p) x', x⟫_ℂ =
          ⟪μ.ρ (d.auxProj y).1 w', w⟫_ℂ * d.matCoeff π v v' (d.auxToG y))
    (hA : ∀ a ∈ d.AGH, π.ρ a = 1) (q : d.auxBar) :
    ((√(modularCharacter (Quotient.out (e q)) : ℝ) : ℝ) : ℂ) *
      ⟪D.σ.ρ (QuotientGroup.mk ⟨((Quotient.out (e q) : ↥(d.auxData.HQ D.FW D.FV)) :
        ↥d.auxData.G), (Quotient.out (e q)).property.2⟩) x', x⟫_ℂ =
      d.matCoeff π v v' (d.auxToG (Quotient.out q)) *
        ⟪μ.ρ (d.auxProj (Quotient.out q)).1 w', w⟫_ℂ * ((√(modularCharacter q : ℝ) : ℝ) : ℂ) := by
  obtain ⟨k, hk⟩ := exists_auxStab_equiv_HQ hW hlen hV
  -- `q` is the class of the `y` with `(y, y)` the representative `s` of `e(q)`
  generalize hs : Quotient.out (e q) = s
  have hys := (congrArg Subtype.val (k.apply_symm_apply s)).symm.trans (hk (k.symm s))
  generalize k.symm s = y at hys
  have hq : q = QuotientGroup.mk y := e.injective (by
    rw [he y s hys, ← hs]; exact (Quotient.out_eq (e q)).symm)
  have hδ : modularCharacter s = modularCharacter q := by
    rw [← e.modularCharacter_apply q, hq, he y s hys]
    exact (TopologicalGroup.IsSES.ofClosedSubgroup _ (isClosed_AGHinHQ _ _)
      ).modularCharacter_eq_of_commute fun a =>
        (Subgroup.mem_center_iff.1 (AGHinHQ_le_center _ _ a.property) s).symm
  have hπ : d.matCoeff π v v' (d.auxToG (Quotient.out q)) = d.matCoeff π v v' (d.auxToG y) := by
    rw [hq]
    exact apply_auxToG_out_of_invariant (matCoeff_mul_of_mem_AGH hA v v') y
  have hμ : (d.auxProj (Quotient.out q)).1 = (d.auxProj y).1 := by
    rw [auxProj_out_fst, hq]; rfl
  have h1 := hc y ⟨s, s.property.2⟩ hys
  rw [hδ, hπ, hμ]
  exact (congrArg _ h1).trans ((mul_comm _ _).trans (congrArg (· * _) (mul_comm _ _)))

variable {j : GL (Fin (d.r + 1)) F × ↥d.G →* d.auxData.LeviQuot D.FW D.FV}
  {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] D.σ.H}

/-- `μ ⊠ π` is trivial on `A_{G,H}` if `π` is trivial on `A_{G̃,H̃}`.
Unified: every local field. -/
theorem trivialOnAGH_of_isOuterTensor (hV : D.FV.top = Submodule.span F (Set.range d.auxE))
    (hj : IsMirabolicLeviMap j) (hB : IsOuterTensor j μ π D.σ B)
    (hA : ∀ a ∈ d.AGH, π.ρ a = 1) : TrivialOnAGH D := by
  rintro _ haP ⟨c, rfl⟩
  -- `(c, c)` is the image of the scalar `y = c` of `H_Q̄`
  let y : ↥d.auxStab := ⟨d.incl (scalarGSpin d.QW c), d.incl_mem_auxStab _⟩
  have hy : (y : GSpin d.QV) = scalarGSpin d.QV c := d.incl_scalarGSpin c
  have hyc : y ∈ d.auxCent := ⟨c, hy.symm⟩
  have hp : d.auxData.diag (scalarGSpin d.auxData.QW c) =
      d.auxData.diag (GSpin.map d.auxIso.toIsometry d.nondeg_QV y) := by
    rw [hy]
    exact congrArg d.auxData.diag (map_scalarGSpin d.auxIso.toIsometry d.nondeg_QV c).symm
  have h1 : (d.auxProj y).1 = 1 := congrArg Prod.fst (d.auxProj_incl (scalarGSpin d.QW c))
  have h := hj.mk_eq hV y ⟨_, haP⟩ hp
  rw [h1] at h
  refine (congrArg D.σ.ρ h).trans (hB.clm_ext fun w v => ?_)
  rw [hB.map_rho_one_left, hA _ (d.auxToG_mem_AGH_iff.2 hyc)]
  rfl

/-- The coefficients of `σ = μ ⊠ π` on `H_Q̄`. -/
private theorem inner_rho_map (hV : D.FV.top = Submodule.span F (Set.range d.auxE))
    (hj : IsMirabolicLeviMap j) (hB : IsOuterTensor j μ π D.σ B) (w w' : μ.H) (v v' : π.H)
    (y : ↥d.auxStab) (p : ↥D.P)
    (hp : (p : ↥d.auxData.G) = d.auxData.diag (GSpin.map d.auxIso.toIsometry d.nondeg_QV y)) :
    ⟪D.σ.ρ (QuotientGroup.mk p) (B w' v'), B w v⟫_ℂ =
      ⟪μ.ρ (d.auxProj y).1 w', w⟫_ℂ * d.matCoeff π v v' (d.auxToG y) :=
  (congrArg (fun m => ⟪D.σ.ρ m (B w' v'), B w v⟫_ℂ) (hj.mk_eq hV y p hp)).trans
    ((congrArg (fun u => ⟪u, B w v⟫_ℂ) (hB.map_rho _ _ w' v')).trans (hB.inner_map _ _ _ _))

/-- **`𝓛_σ` on pure tensors is `𝒫²`** (Thesis, (9.3.14), (9.3.16); Beuzart-Plessis, Astérisque 418,
(7.4.13), (7.4.15), pp. 175–176): for `σ = μ ⊠ π`, the integrands of `𝓛_σ(w ⊗ v, w' ⊗ v')` and of
`𝒫²_{w,w'}` at the coefficient of `π` correspond under `exists_auxBar_equiv_HQ`.  The constant
compares the two Haar measures.  Unified: every local field. -/
theorem exists_Lsigma_eq_mirabolicIntegral (hW : D.FW.top = ⊥)
    (hlen : D.FV.len ≤ 1) (hV : D.FV.top = Submodule.span F (Set.range d.auxE))
    (hj : IsMirabolicLeviMap j) (hB : IsOuterTensor j μ π D.σ B)
    (hA : ∀ a ∈ d.AGH, π.ρ a = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ w w' v v', d.auxData.Lsigma D (B w v) (B w' v') =
      c * d.mirabolicIntegral μ w w' (d.matCoeff π v v') := by
  obtain ⟨e, he⟩ := exists_auxBar_equiv_HQ hW hlen hV
  refine ⟨(haarFactor e : ℝ)⁻¹, inv_pos.2 (haarFactor_pos e), fun w w' v v' => ?_⟩
  have hc := inner_rho_map hV hj hB w w' v v'
  have hA' : ∀ a ∈ d.AGH, π.ρ a v' = v' := fun a ha => by rw [hA a ha]; rfl
  have h := integral_comp_cme e fun q => ((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
      ⟪D.σ.ρ (QuotientGroup.mk ⟨((Quotient.out q : ↥(d.auxData.HQ D.FW D.FV)) :
        ↥d.auxData.G), (Quotient.out q).property.2⟩) (B w' v'), B w v⟫_ℂ
  have h1 : d.mirabolicIntegral μ w w' (d.matCoeff π v v') =
      (haarFactor e : ℝ) • d.auxData.Lsigma D (B w v) (B w' v') :=
    (integral_congr_ae (.of_forall fun q =>
      (Lsigma_integrand_equiv hW hlen hV he hc hA q).symm)).trans h
  rw [h1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (NNReal.coe_ne_zero.2 (haarFactor_pos e).ne'), Complex.ofReal_one, one_mul]

/-- `σ = μ ⊠ π` is tempered if `μ` and `π` are, for the Levi quotient `GL(Z') × G̃(F)`.
Unified: every local field. -/
theorem weaklyContainedIn_of_isOuterTensor (hW : D.FW.top = ⊥) (hlen : D.FV.len ≤ 1)
    (hV : D.FV.top = Submodule.span F (Set.range d.auxE))
    [MeasurableSpace (GL (Fin (d.r + 1)) F)] [BorelSpace (GL (Fin (d.r + 1)) F)]
    (hj : IsMirabolicLeviMap j) (hB : IsOuterTensor j μ π D.σ B)
    (hμ : WeaklyContainedIn μ (leftRegular (GL (Fin (d.r + 1)) F)))
    (hπ : WeaklyContainedIn π (leftRegular ↥d.G)) :
    WeaklyContainedIn D.σ (leftRegular (d.auxData.LeviQuot D.FW D.FV)) := by
  have := secondCountableTopology_GL F (Fin (d.r + 1))
  exact hB.weaklyContainedIn_of_isHomeomorph (hj.isHomeomorph hW hlen hV) hμ hπ

end AnyLocalField

section PAdic

variable [PAdicField F] {d : GGPData F} {D : d.auxData.ParIndData}
  {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} {π : UnitaryRep ↥d.G}
  {j : GL (Fin (d.r + 1)) F × ↥d.G →* d.auxData.LeviQuot D.FW D.FV}
  {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] D.σ.H}

/-- **`𝒫²` converges on the coefficients of `π`** (Thesis, (9.3.16); Beuzart-Plessis,
Astérisque 418, (7.4.15), p. 176), if `H Q̄` is open and `σ = μ ⊠ π` is tempered, by the convergence
of `𝓛_σ`. -/
theorem integrable_mirabolicIntegral_matCoeff (hW : D.FW.top = ⊥)
    (hlen : D.FV.len ≤ 1) (hV : D.FV.top = Submodule.span F (Set.range d.auxE))
    (hopen : IsOpen ((d.auxData.H : Set ↥d.auxData.G) * (D.P : Set ↥d.auxData.G)))
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.auxData.LeviQuot D.FW D.FV)))
    (hj : IsMirabolicLeviMap j) (hB : IsOuterTensor j μ π D.σ B)
    (hA : ∀ a ∈ d.AGH, π.ρ a = 1)
    {w w' : μ.H} (hw : w ∈ smoothVectors μ) (hw' : w' ∈ smoothVectors μ)
    {v v' : π.H} (hv : v ∈ smoothVectors π) (hv' : v' ∈ smoothVectors π) :
    Integrable (fun q : d.auxBar => d.matCoeff π v v' (d.auxToG (Quotient.out q)) *
      ⟪μ.ρ (d.auxProj (Quotient.out q)).1 w', w⟫_ℂ *
      ((√(modularCharacter q : ℝ) : ℝ) : ℂ)) haar := by
  have hjo := (hj.isHomeomorph hW hlen hV).isOpenMap
  have hσA := trivialOnAGH_of_isOuterTensor hV hj hB hA
  have hA' : ∀ a ∈ d.AGH, π.ρ a v' = v' := fun a ha => by rw [hA a ha]; rfl
  obtain ⟨e, he⟩ := exists_auxBar_equiv_HQ hW hlen hV
  have h := integrable_Lsigma (d := d.auxData) rfl D hopen hσ hσA
    (hB.map_mem_smoothVectors hjo hw hv) (hB.map_mem_smoothVectors hjo hw' hv')
  exact ((integrable_comp_cme_iff e _).2 h).congr (.of_forall fun q =>
    Lsigma_integrand_equiv hW hlen hV he (inner_rho_map hV hj hB w w' v v') hA q)

/-- **`𝓛_σ ≠ 0` can be tested on pure tensors of smooth vectors** (Beuzart-Plessis, Astérisque 418,
p. 175), if `H Q̄` is open and `σ = μ ⊠ π` is tempered, by density
(`IsOuterTensor.fixedSpace_le_topologicalClosure_span`) and `exists_norm_Lsigma_le`. -/
theorem exists_Lsigma_ne_zero_iff_tensor (hW : D.FW.top = ⊥)
    (hlen : D.FV.len ≤ 1) (hV : D.FV.top = Submodule.span F (Set.range d.auxE))
    (hopen : IsOpen ((d.auxData.H : Set ↥d.auxData.G) * (D.P : Set ↥d.auxData.G)))
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.auxData.LeviQuot D.FW D.FV)))
    (hj : IsMirabolicLeviMap j) (hB : IsOuterTensor j μ π D.σ B)
    (hA : ∀ a ∈ d.AGH, π.ρ a = 1) :
    (∃ v ∈ smoothVectors D.σ, ∃ v' ∈ smoothVectors D.σ, d.auxData.Lsigma D v v' ≠ 0) ↔
      ∃ w ∈ smoothVectors μ, ∃ w' ∈ smoothVectors μ, ∃ v ∈ smoothVectors π,
        ∃ v' ∈ smoothVectors π, d.auxData.Lsigma D (B w v) (B w' v') ≠ 0 := by
  have hjh := hj.isHomeomorph hW hlen hV
  constructor
  swap
  · rintro ⟨w, hw, w', hw', v, hv, v', hv', h⟩
    exact ⟨_, hB.map_mem_smoothVectors hjh.isOpenMap hw hv, _,
      hB.map_mem_smoothVectors hjh.isOpenMap hw' hv', h⟩
  rintro ⟨x, hx, x', hx', hne⟩
  by_contra! h0
  refine hne ?_
  -- `x` and `x'` are fixed by `j(K_A × K_C)`, with `K_A`, `K_C` open
  obtain ⟨U, hU, hUx⟩ := (mem_smoothVectors_iff D.σ).1 hx
  obtain ⟨U', hU', hUx'⟩ := (mem_smoothVectors_iff D.σ).1 hx'
  obtain ⟨KA, KC, hKA, hKC, hle⟩ := exists_isOpen_prod_le
    (U := (U ⊓ U').comap j) ((hU.inter hU').preimage hjh.continuous)
  have hK : IsOpen (((KA.prod KC).map j : Subgroup _) : Set (d.auxData.LeviQuot D.FW D.FV)) :=
    hjh.isOpenMap _ (hKA.prod hKC)
  replace hle := Subgroup.map_le_iff_le_comap.2 hle
  have hfA : fixedSpace μ KA ≤ smoothVectors μ := fixedSpace_le_smoothVectors _ hKA
  have hfC : fixedSpace π KC ≤ smoothVectors π := fixedSpace_le_smoothVectors _ hKC
  have hσA := trivialOnAGH_of_isOuterTensor hV hj hB hA
  let S : Set D.σ.H := {x | ∃ w ∈ fixedSpace μ KA, ∃ v ∈ fixedSpace π KC, x = B w v}
  have hS : S ⊆ fixedSpace D.σ ((KA.prod KC).map j) := by
    rintro _ ⟨w, hw, v, hv, rfl⟩
    exact hB.map_mem_fixedSpace hw hv
  have hsmul : ∀ (a : ℂ), ∀ x ∈ S, a • x ∈ S := by
    rintro a _ ⟨w, hw, v, hv, rfl⟩
    exact ⟨a • w, Submodule.smul_mem _ a hw, v, hv, by rw [map_smul]; rfl⟩
  have h00 : ∀ x ∈ S, ∀ y ∈ S, d.auxData.Lsigma D x y = 0 := by
    rintro _ ⟨w, hw, v, hv, rfl⟩ _ ⟨w', hw', v', hv', rfl⟩
    exact h0 w (hfA hw) w' (hfA hw') v (hfC hv) v' (hfC hv')
  have h := @Lsigma_eq_zero_of_le_topologicalClosure_span _ _ _ d.auxData rfl D hopen hσ hσA _ hK
  exact h hS hsmul (hB.fixedSpace_le_topologicalClosure_span KA KC) h00
    x (fun k hk => hUx k (hle hk).1) x' (fun k hk => hUx' k (hle hk).2)

end PAdic

section Final

variable {F : Type} [iN : NontriviallyNormedField F] [iP : PAdicField F]

/-- **`𝒫²` of the coefficients of `π` vanishes identically if and only if `𝓛_π` does**, if
`H Q̄` is open and there is `σ = μ ⊠ π` on the Levi quotient: `exists_mirabolicIntegral_ne_zero_iff`
with the convergence `integrable_mirabolicIntegral_matCoeff`. -/
private theorem exists_mirabolicIntegral_ne_zero_iff_of_isOuterTensor {d : GGPData F}
    {D : d.auxData.ParIndData} (hW : D.FW.top = ⊥)
    (hlen : D.FV.len ≤ 1) (hV : D.FV.top = Submodule.span F (Set.range d.auxE))
    (hopen : IsOpen ((d.auxData.H : Set ↥d.auxData.G) * (D.P : Set ↥d.auxData.G)))
    [MeasurableSpace (GL (Fin (d.r + 1)) F)] [BorelSpace (GL (Fin (d.r + 1)) F)]
    {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} (hμ : IsTempered μ) {χ : CentralCharOn d}
    {π : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π)
    {j : GL (Fin (d.r + 1)) F × ↥d.G →* d.auxData.LeviQuot D.FW D.FV}
    (hj : IsMirabolicLeviMap j)
    {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] D.σ.H} (hB : IsOuterTensor j μ π D.σ B)
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) :
    (∃ w ∈ smoothVectors μ, ∃ w' ∈ smoothVectors μ, ∃ v ∈ localSmoothVectors F π,
      ∃ v' ∈ localSmoothVectors F π, d.mirabolicIntegral μ w w' (d.matCoeff π v v') ≠ 0) ↔
      d.LpiNeZero χ ψ IW π := by
  have hs : localSmoothVectors F π = smoothVectors π := localSmoothVectors_of_isUltrametricDist _
  -- the instances are given explicitly: with `_` the unification of the type of `B` is very slow
  have hσ := @weaklyContainedIn_of_isOuterTensor F iN iP.toLocalField d D μ π j B
    hW hlen hV _ _ hj hB hμ.2 hπ.weaklyContainedIn
  have h₁ := exists_mirabolicIntegral_ne_zero_iff hμ ψ IW (χ := χ) (π := π) hπ
  have h₂ := @integrable_mirabolicIntegral_matCoeff F iN iP d D μ π j B hW hlen hV hopen hσ hj hB
    fun _ => hπ.rho_eq_one
  exact h₁ fun w hw w' hw' v hv v' hv' => h₂ hw hw' (hs ▸ hv) (hs ▸ hv')

/-- **`𝓛_σ ≠ 0` if and only if `𝓛_π ≠ 0`, for `σ = μ ⊠ π`** with `μ` irreducible tempered and `π`
tempered, if `H Q̄` is open (Thesis, Prop. 9.3.7, proof, (9.3.13)–(9.3.15); Beuzart-Plessis,
Astérisque 418, (7.4.12), p. 174, and pp. 175–176).  `π` may be reducible. -/
theorem exists_Lsigma_ne_zero_iff {d : GGPData F} {D : d.auxData.ParIndData} (hW : D.FW.top = ⊥)
    (hlen : D.FV.len ≤ 1) (hV : D.FV.top = Submodule.span F (Set.range d.auxE))
    (hopen : IsOpen ((d.auxData.H : Set ↥d.auxData.G) * (D.P : Set ↥d.auxData.G)))
    [MeasurableSpace (GL (Fin (d.r + 1)) F)] [BorelSpace (GL (Fin (d.r + 1)) F)]
    {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} (hμ : IsTempered μ) {χ : CentralCharOn d}
    {π : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π)
    {j : GL (Fin (d.r + 1)) F × ↥d.G →* d.auxData.LeviQuot D.FW D.FV}
    (hj : IsMirabolicLeviMap j)
    {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] D.σ.H} (hB : IsOuterTensor j μ π D.σ B)
    (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) :
    (∃ v ∈ smoothVectors D.σ, ∃ v' ∈ smoothVectors D.σ, d.auxData.Lsigma D v v' ≠ 0) ↔
      ∃ v ∈ localSmoothVectors F π, ∃ v' ∈ localSmoothVectors F π,
        d.Lpi χ ψ IW π v v' ≠ 0 := by
  have hA : ∀ a ∈ d.AGH, π.ρ a = 1 := fun _ => hπ.rho_eq_one
  have hs : localSmoothVectors F π = smoothVectors π := localSmoothVectors_of_isUltrametricDist _
  have hσ := @weaklyContainedIn_of_isOuterTensor F iN iP.toLocalField d D μ π j B
    hW hlen hV _ _ hj hB hμ.2 hπ.weaklyContainedIn
  obtain ⟨c, hc, h⟩ := @exists_Lsigma_eq_mirabolicIntegral F iN iP.toLocalField d D μ π j B
    hW hlen hV hj hB hA
  have h₁ := @exists_mirabolicIntegral_ne_zero_iff_of_isOuterTensor F iN iP d D hW hlen hV hopen
    _ _ μ hμ χ π hπ j hj B hB ψ IW
  have h₂ := @exists_Lsigma_ne_zero_iff_tensor F iN iP d D μ π j B hW hlen hV hopen hσ hj hB hA
  have hm : ∀ w w' v v', d.auxData.Lsigma D (B w v) (B w' v') ≠ 0 ↔
      d.mirabolicIntegral μ w w' (d.matCoeff π v v') ≠ 0 := fun w w' v v' => by
    rw [h, mul_ne_zero_iff]
    exact and_iff_right (Complex.ofReal_ne_zero.2 hc.ne')
  rw [hs] at h₁
  refine h₂.trans (Iff.trans ?_ h₁)
  simp only [hm]

/-- `𝓛_{i(σ)} ≠ 0 ⇔ 𝓛_σ ≠ 0` if `r = 0`, `H Q̄` is open and `σ` is tempered (Thesis, (9.3.12);
Beuzart-Plessis, Astérisque 418, (7.4.11), p. 174): `exists_Lpi_parInd_ne_zero_iff` in terms of
`LpiNeZero` and `AGActsBy`. -/
theorem LpiNeZero_parInd_iff_Lsigma {d : GGPData F} (hr : d.r = 0) (D : d.ParIndData)
    (hopen : IsOpen ((d.H : Set ↥d.G) * (D.P : Set ↥d.G)))
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.LeviQuot D.FW D.FV))) {χ : CentralCharOn d}
    (hχ : D.AGActsBy χ) (ψ : NontrivialAddChar F) (IW : d.IwasawaDatum) :
    d.LpiNeZero χ ψ IW (d.parInd D) ↔
      ∃ v ∈ smoothVectors D.σ, ∃ v' ∈ smoothVectors D.σ, d.Lsigma D v v' ≠ 0 := by
  have h := exists_Lpi_parInd_ne_zero_iff hr D hopen hσ (χ := χ)
  exact h hχ ψ IW

/-- **The first step of the proof of Thesis Prop. 9.3.7** (Beuzart-Plessis, Astérisque 418,
Prop. 7.4.1, pp. 172–180, first case): codimension one and `(a, b) = (0, 1)`, for the pair `(Ṽ, V₁)`
and the stabilizer of `Z'`. -/
theorem mirabolicComparison : MirabolicComparison F := by
  refine ⟨fun d FW FV hW hlen hV => exists_isMirabolicLeviMap hW hlen hV, ?_⟩
  intro d D hW hlen hV hopen hσ χ₁ hχ₁ i₁ i₂ μ hμ χ π hπ j hj B hB ψ IW₁ IW
  have h₁ := LpiNeZero_parInd_iff_Lsigma (d := d.auxData) rfl D hopen hσ (χ := χ₁)
  have h₂ := @exists_Lsigma_ne_zero_iff F iN iP d D hW hlen hV hopen i₁ i₂ μ hμ χ π hπ j hj B hB
    ψ IW
  exact (h₁ hχ₁ ψ IW₁).trans h₂

/-- **`𝓛_{i(μ ⊠ π)} ≠ 0` if and only if `𝓛_π ≠ 0`** for `μ` irreducible tempered on `GL(Z')` and `π`
tempered, for the pair `(Ṽ, V₁)` and the stabilizer of `Z'`: `mirabolicComparison` without the
hypotheses that `H Q̄` is open (`isOpen_auxData_H_mul_whittB`) and that `μ ⊠ π` is tempered
(`weaklyContainedIn_of_isOuterTensor`). -/
theorem lpiNeZero_parInd_iff_of_isOuterTensor {d : GGPData F} {D : d.auxData.ParIndData}
    (hW : D.FW.top = ⊥) (hlen : D.FV.len ≤ 1)
    (hV : D.FV.top = Submodule.span F (Set.range d.auxE)) {χ₁ : CentralCharOn d.auxData}
    (hχ₁ : D.AGActsBy χ₁)
    [MeasurableSpace (GL (Fin (d.r + 1)) F)] [BorelSpace (GL (Fin (d.r + 1)) F)]
    {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} (hμ : IsTempered μ) {χ : CentralCharOn d}
    {π : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π)
    {j : GL (Fin (d.r + 1)) F × ↥d.G →* d.auxData.LeviQuot D.FW D.FV}
    (hj : IsMirabolicLeviMap j)
    {B : μ.H →ₗ[ℂ] π.H →ₗ[ℂ] D.σ.H} (hB : IsOuterTensor j μ π D.σ B)
    (ψ : NontrivialAddChar F) (IW₁ : d.auxData.IwasawaDatum) (IW : d.IwasawaDatum) :
    d.auxData.LpiNeZero χ₁ ψ IW₁ (d.auxData.parInd D) ↔ d.LpiNeZero χ ψ IW π := by
  have hσ := @weaklyContainedIn_of_isOuterTensor F iN iP.toLocalField d D μ π j B
    hW hlen hV _ _ hj hB hμ.2 hπ.weaklyContainedIn
  have h := mirabolicComparison.lpiNeZero_iff d D hW hlen hV
    (d.isOpen_auxData_H_mul_whittB hW hlen hV) hσ χ₁ hχ₁ μ hμ χ π hπ j hj
  exact h B hB ψ IW₁ IW

/-- **`𝒫²` of the coefficients of `π` vanishes identically if and only if `𝓛_π` does**
(Beuzart-Plessis, Astérisque 418, (7.4.12) from (7.4.14), p. 176; Thesis, (9.3.13) and (9.3.15)):
`exists_mirabolicIntegral_ne_zero_iff` without its hypothesis on convergence, if `H Q̄` is open in
`GSpin(Ṽ) × GSpin(V₁)` for the stabilizer `Q̄` of `Z'`.  The convergence is that of `𝓛_σ` for
`σ = μ ⊠ π` (`integrable_mirabolicIntegral_matCoeff`).  That `H Q̄` is open is a hypothesis here; it
holds (Beuzart-Plessis, p. 174), and `exists_mirabolicIntegral_matCoeff_ne_zero_iff` is the
statement without it. -/
theorem exists_mirabolicIntegral_ne_zero_iff_of_isOpen {d : GGPData F}
    (hopen : IsOpen ((d.auxData.H : Set ↥d.auxData.G) *
      (d.auxData.whittB (.bot d.auxData.QW) d.isHypFrame_aux.stepFlag : Set ↥d.auxData.G)))
    [MeasurableSpace (GL (Fin (d.r + 1)) F)] [BorelSpace (GL (Fin (d.r + 1)) F)]
    {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} (hμ : IsTempered μ) {χ : CentralCharOn d}
    {π : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) :
    (∃ w ∈ smoothVectors μ, ∃ w' ∈ smoothVectors μ, ∃ v ∈ localSmoothVectors F π,
      ∃ v' ∈ localSmoothVectors F π, d.mirabolicIntegral μ w w' (d.matCoeff π v v') ≠ 0) ↔
      ∃ v ∈ localSmoothVectors F π, ∃ v' ∈ localSmoothVectors F π,
        d.Lpi χ ψ IW π v v' ≠ 0 := by
  have hlen := d.isHypFrame_aux.stepFlag_len
  have hV := d.isHypFrame_aux.stepFlag_top
  -- a compact subgroup `K` with `G = Q̄ K`
  obtain ⟨FW₀, hW₀, hWr⟩ := (IsotropicFlag.bot d.auxData.QW).exists_isFull_refines d.auxData.nondeg
  obtain ⟨FV₀, hV₀, hVr⟩ :=
    d.isHypFrame_aux.stepFlag.exists_isFull_refines d.auxData.nondeg_QV
  obtain ⟨J, rfl, rfl⟩ := exists_iwasawaDatum_of_isFull hW₀ hV₀
  -- `σ = μ ⊠ π`
  obtain ⟨j, hj⟩ := exists_isMirabolicLeviMap (d := d) (FW := .bot _) rfl hlen hV
  let D : d.auxData.ParIndData :=
    { FW := .bot _
      FV := d.isHypFrame_aux.stepFlag
      K := J.K
      isCompact_K := J.isCompact_K
      mul_eq := fun g => by
        obtain ⟨p, hp, k, hk, h⟩ := J.mul_eq g
        exact ⟨p, d.auxData.whittB_le_of_refines hWr hVr hp, k, hk, h⟩
      σ := (μ.outerTensor π).comapCME j.symm }
  have hB₀ := isOuterTensor_outerTensor μ π
  have hB : IsOuterTensor (σ := D.σ) j.toMulEquiv.toMonoidHom μ π _ := hB₀.comapCME j.symm
  have h := @exists_mirabolicIntegral_ne_zero_iff_of_isOuterTensor F iN iP d D rfl hlen hV hopen
    _ _ μ hμ χ π hπ _ hj _ hB ψ IW
  exact h

/-- **`𝒫²` of the coefficients of `π` vanishes identically if and only if `𝓛_π` does**, for `μ`
irreducible tempered and `π` tempered: `exists_mirabolicIntegral_ne_zero_iff_of_isOpen` for every
datum, by `isOpen_auxData_H_mul_whittB`. -/
theorem exists_mirabolicIntegral_matCoeff_ne_zero_iff {d : GGPData F}
    [MeasurableSpace (GL (Fin (d.r + 1)) F)] [BorelSpace (GL (Fin (d.r + 1)) F)]
    {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} (hμ : IsTempered μ) {χ : CentralCharOn d}
    {π : UnitaryRep ↥d.G} (hπ : d.IsTemperedChi χ π) (ψ : NontrivialAddChar F)
    (IW : d.IwasawaDatum) :
    (∃ w ∈ smoothVectors μ, ∃ w' ∈ smoothVectors μ, ∃ v ∈ localSmoothVectors F π,
      ∃ v' ∈ localSmoothVectors F π, d.mirabolicIntegral μ w w' (d.matCoeff π v v') ≠ 0) ↔
      ∃ v ∈ localSmoothVectors F π, ∃ v' ∈ localSmoothVectors F π,
        d.Lpi χ ψ IW π v v' ≠ 0 :=
  exists_mirabolicIntegral_ne_zero_iff_of_isOpen (d.isOpen_auxData_H_mul_whittB rfl
    d.isHypFrame_aux.stepFlag_len d.isHypFrame_aux.stepFlag_top) hμ hπ ψ IW

end Final

end GGPData

end GSpinGGP
