/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.ModularCharacterNormal
import GSpinGGP.GGP.GLLiftLevi
import GSpinGGP.TraceFormula.CodimOneInduction
import GSpinGGP.TraceFormula.MirabolicExpansion

/-!
# The stabilizer of `Z'` in `GSpin(Ṽ) × GSpin(V₁)`, and the forms `𝓛_σ` and `𝒫²`

Let `d` be a GGP datum for `W ⊂ V`, `Ṽ = d.QV` and `d.auxData` the pair `(Ṽ, V₁)` of codimension
one (Thesis §9.3; Beuzart-Plessis, Astérisque 418, §7.4).  Let `Q̄` be the stabilizer of the
isotropic subspace `Z'` of `V₁` in `GSpin(Ṽ) × GSpin(V₁)`, given by a flag `F_V` of length at most
`1` with `F_V.top = Z'` and a flag `F_W` with `F_W.top = 0`.

* `GGPData.exists_auxStab_equiv_HQ`, `GGPData.exists_auxBar_equiv_HQ`: `y ↦ (y, y)` identifies the
  stabilizer `auxStab` of `Z'` in `GSpin(Ṽ)` with `H_Q̄ = H ∩ Q̄`, and `auxStab/A` with
  `H_Q̄/A_{G,H}`.
* `GGPData.exists_mirabolicLeviEquiv`: the Levi quotient of `Q̄` is `GL(Z') × G̃(F)`.
* `GGPData.mk_diag_eq_mk`: the class in it of an element `(y, y)` of `H_Q̄`.
* `GGPData.exists_Lsigma_eq_mirabolicIntegral_of_inner_eq`: `𝓛_σ(x, x') = c 𝒫²_{w,w'}(φ)` with
  `c > 0`, for `φ` the coefficient of `π` at `v, v'`, if the coefficient of `σ` at `x, x'` is on
  `H_Q̄` the product of those of `μ` and `π`.  For `σ = μ ⊠ π` this holds at `x = w ⊗ v`,
  `x' = w' ⊗ v'`.
* `GGPData.integrable_mirabolicIntegral_of_inner_eq`: in that case `𝒫²_{w,w'}(φ)` converges
  absolutely, if `H Q̄` is open and `σ` is tempered.

**Three cases.**  Everything except the last theorem holds over every local field.  The last one is
for non-archimedean `F`, since it uses `integrable_Lsigma`, where smooth vectors are those fixed by
an open subgroup.  The change of variables is the same over `ℝ` and `ℂ`.  The passage from pure
tensors `w ⊗ v` to all smooth vectors of `σ` is different there: continuity of `𝓛_σ` in the Fréchet
topology replaces the bound of `exists_norm_Lsigma_le` on the vectors fixed by an open subgroup.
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

omit [LocalField F] in
private theorem len_eq_zero_of_top_eq_bot {V : Type*} [AddCommGroup V] [Module F V]
    {Q : QuadraticForm F V} {FL : IsotropicFlag Q} (h : FL.top = ⊥) : FL.len = 0 := by
  by_contra h0
  have h1 := FL.strictMono (show (0 : Fin (FL.len + 1)) < Fin.last FL.len from
    Fin.pos_iff_ne_zero.2 fun h => h0 (congrArg Fin.val h))
  rw [FL.sub_zero] at h1
  exact h1.ne' h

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
  rw [flagStab_eq_top_of_len_eq_zero FW (len_eq_zero_of_top_eq_bot hW)]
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
`GSpin(Ṽ) × GSpin(V₁)` stabilizing `Z'`: `(A, g)` goes to the class of `(g_Ṽ, (A, g_W̃))`.
Unified: every local field. -/
theorem exists_mirabolicLeviEquiv {FW : IsotropicFlag d.auxData.QW}
    {FV : IsotropicFlag d.auxData.QV} (hW : FW.top = ⊥) (hlen : FV.len ≤ 1)
    (hV : FV.top = Submodule.span F (Set.range d.auxE)) :
    ∃ j : (GL (Fin (d.r + 1)) F × ↥d.G) ≃ₜ* d.auxData.LeviQuot FW FV,
      ∀ A g, ∃ p : ↥(d.auxData.whittB FW FV),
        (p : ↥d.auxData.G) = d.auxData.pair (GSpin.map d.auxIso.toIsometry d.nondeg_QV (d.snd g),
          glLeviHom d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux (A, d.fst g)) ∧
        j (A, g) = QuotientGroup.mk p := by
  have hr : LinearMap.range d.auxIso.toIsometry.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.2 d.auxIso.toLinearEquiv.surjective
  have h0 : IsHypFrame d.auxData.QW (LinearMap.range d.auxIso.toIsometry.toLinearMap)
      (Fin.elim0 : Fin 0 → _) Fin.elim0 :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun v => by
      rw [hr]; exact ⟨fun _ i => i.elim0, fun _ => trivial⟩⟩
  obtain ⟨Θ, hΘ⟩ := d.auxData.exists_leviQuot_equiv
    ((len_eq_zero_of_top_eq_bot hW).trans_le zero_le_one) hlen d.nondeg_QV d.nondeg h0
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

/-- **`(y, y) ∈ H_Q̄` has the class of `(p(y), (q(y), y))`**, where `auxProj y = (p(y), q(y))`: it
differs from the representative `(y, (p(y), q(y)))` by an element of the unipotent radical.
Unified: every local field. -/
theorem mk_diag_eq_mk {FW : IsotropicFlag d.auxData.QW}
    {FV : IsotropicFlag d.auxData.QV} (hV : FV.top = Submodule.span F (Set.range d.auxE))
    (y : ↥d.auxStab) {p p' : ↥(d.auxData.whittB FW FV)}
    (hp : (p : ↥d.auxData.G) = d.auxData.diag (GSpin.map d.auxIso.toIsometry d.nondeg_QV y))
    (hp' : (p' : ↥d.auxData.G) = d.auxData.pair (GSpin.map d.auxIso.toIsometry d.nondeg_QV y,
      glLeviHom d.auxData.nondeg_QV d.nondeg d.isHypFrame_aux (d.auxProj y))) :
    (QuotientGroup.mk p : d.auxData.LeviQuot FW FV) = QuotientGroup.mk p' := by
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
    (hA : ∀ a ∈ d.AGH, π.ρ a v' = v') (q : d.auxBar) :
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
    rw [← modularCharacter_continuousMulEquiv e q, hq, he y s hys]
    exact (TopologicalGroup.IsSES.ofClosedSubgroup _ (isClosed_AGHinHQ _ _)
      ).modularCharacter_eq_of_commute fun a =>
        (Subgroup.mem_center_iff.1 (AGHinHQ_le_center _ _ a.property) s).symm
  have hπ : d.matCoeff π v v' (d.auxToG (Quotient.out q)) = d.matCoeff π v v' (d.auxToG y) := by
    rw [hq]
    refine comp_out_mk_of_invariant d.auxCent (f := fun y => d.matCoeff π v v' (d.auxToG y))
      (fun g n hn => ?_) y
    change ⟪π.ρ (d.auxToG (g * n)) v', v⟫_ℂ = ⟪π.ρ (d.auxToG g) v', v⟫_ℂ
    rw [map_mul, map_mul]
    exact congrArg (fun u => ⟪π.ρ (d.auxToG g) u, v⟫_ℂ) (hA _ (d.auxToG_mem_AGH_iff.2 hn))
  have hμ : (d.auxProj (Quotient.out q)).1 = (d.auxProj y).1 := by
    rw [auxProj_out_fst, hq]; rfl
  have h1 := hc y ⟨s, s.property.2⟩ hys
  rw [hδ, hπ, hμ]
  exact (congrArg _ h1).trans ((mul_comm _ _).trans (congrArg (· * _) (mul_comm _ _)))

/-- **`𝓛_σ` is `𝒫²`** (Thesis, (9.3.14), (9.3.16); Beuzart-Plessis, Astérisque 418,
(7.4.13), (7.4.15), pp. 175–176), for vectors `x, x'` of `σ`, `w, w'` of `μ` and `v, v'` of `π`
whose coefficients are related by `(x, σ(y, y)x') = (w, μ(p(y))w') (v, π(q(y), y)v')`.
For `σ = μ ⊠ π` these are the tensors `x = w ⊗ v`, `x' = w' ⊗ v'`.
The constant compares the two Haar measures.  Unified: every local field. -/
theorem exists_Lsigma_eq_mirabolicIntegral_of_inner_eq (hW : D.FW.top = ⊥) (hlen : D.FV.len ≤ 1)
    (hV : D.FV.top = Submodule.span F (Set.range d.auxE)) :
    ∃ c : ℝ, 0 < c ∧ ∀ {x x' : D.σ.H} {w w' : μ.H} {v v' : π.H},
      (∀ (y : ↥d.auxStab) (p : ↥D.P),
        (p : ↥d.auxData.G) = d.auxData.diag (GSpin.map d.auxIso.toIsometry d.nondeg_QV y) →
          ⟪D.σ.ρ (QuotientGroup.mk p) x', x⟫_ℂ =
            ⟪μ.ρ (d.auxProj y).1 w', w⟫_ℂ * d.matCoeff π v v' (d.auxToG y)) →
      (∀ a ∈ d.AGH, π.ρ a v' = v') →
      d.auxData.Lsigma D x x' = c * d.mirabolicIntegral μ w w' (d.matCoeff π v v') := by
  obtain ⟨e, he⟩ := exists_auxBar_equiv_HQ hW hlen hV
  refine ⟨(haarFactor e : ℝ)⁻¹, inv_pos.2 (haarFactor_pos e), fun {x x' w w' v v'} hc hA => ?_⟩
  have h := integral_comp_cme e fun q => ((√(modularCharacter (Quotient.out q) : ℝ) : ℝ) : ℂ) *
      ⟪D.σ.ρ (QuotientGroup.mk ⟨((Quotient.out q : ↥(d.auxData.HQ D.FW D.FV)) :
        ↥d.auxData.G), (Quotient.out q).property.2⟩) x', x⟫_ℂ
  have h1 : d.mirabolicIntegral μ w w' (d.matCoeff π v v') =
      (haarFactor e : ℝ) • d.auxData.Lsigma D x x' :=
    (integral_congr_ae (.of_forall fun q =>
      (Lsigma_integrand_equiv hW hlen hV he hc hA q).symm)).trans h
  rw [h1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (NNReal.coe_ne_zero.2 (haarFactor_pos e).ne'), Complex.ofReal_one, one_mul]

end AnyLocalField

section PAdic

variable [PAdicField F] {d : GGPData F} {D : d.auxData.ParIndData}
  {μ : UnitaryRep (GL (Fin (d.r + 1)) F)} {π : UnitaryRep ↥d.G}

/-- **`𝒫²` converges on the coefficients of `π`** (Thesis, (9.3.16); Beuzart-Plessis,
Astérisque 418, (7.4.15), p. 176), by the convergence of `𝓛_σ` at smooth vectors `x, x'` of `σ`
whose coefficient is the product of those of `μ` and `π`. -/
theorem integrable_mirabolicIntegral_of_inner_eq (hW : D.FW.top = ⊥) (hlen : D.FV.len ≤ 1)
    (hV : D.FV.top = Submodule.span F (Set.range d.auxE))
    (hopen : IsOpen ((d.auxData.H : Set ↥d.auxData.G) * (D.P : Set ↥d.auxData.G)))
    (hσ : WeaklyContainedIn D.σ (leftRegular (d.auxData.LeviQuot D.FW D.FV)))
    (hσA : TrivialOnAGH D) {x x' : D.σ.H} (hx : x ∈ smoothVectors D.σ)
    (hx' : x' ∈ smoothVectors D.σ) {w w' : μ.H} {v v' : π.H}
    (hc : ∀ (y : ↥d.auxStab) (p : ↥D.P),
      (p : ↥d.auxData.G) = d.auxData.diag (GSpin.map d.auxIso.toIsometry d.nondeg_QV y) →
        ⟪D.σ.ρ (QuotientGroup.mk p) x', x⟫_ℂ =
          ⟪μ.ρ (d.auxProj y).1 w', w⟫_ℂ * d.matCoeff π v v' (d.auxToG y))
    (hA : ∀ a ∈ d.AGH, π.ρ a v' = v') :
    Integrable (fun q : d.auxBar => d.matCoeff π v v' (d.auxToG (Quotient.out q)) *
      ⟪μ.ρ (d.auxProj (Quotient.out q)).1 w', w⟫_ℂ *
      ((√(modularCharacter q : ℝ) : ℝ) : ℂ)) haar := by
  obtain ⟨e, he⟩ := exists_auxBar_equiv_HQ hW hlen hV
  have h := integrable_Lsigma (d := d.auxData) rfl D hopen hσ hσA hx hx'
  exact ((integrable_comp_cme_iff e _).2 h).congr (.of_forall fun q =>
    Lsigma_integrand_equiv hW hlen hV he hc hA q)

end PAdic

end GGPData

end GSpinGGP
