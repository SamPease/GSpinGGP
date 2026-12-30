/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.TxEllRegular
import TauCeti.LinearAlgebra.End.Prod

/-!
# The components of an elliptic regular element of `G_x` are elliptic regular

Let `x ∈ GSpin(W)(F)` be semisimple, `d' = d.restrictFix x hx` the GGP datum of `(W'_x, V'_x)`
and `centProd : G'_x(F) × T_x(F) × T_x(F) → G_x(F)`, `(g', t₁, t₂) ↦ ι(g') · (t₁, incl t₂)`, the
decomposition `G_x = G'_x × H''_x × H''_x` of Beuzart-Plessis, Astérisque 418, (11.1.1), p. 234.
If `y = centProd (g', t₁, t₂)` is elliptic regular in `G(F)` and neither `W` nor `V` is a
hyperbolic plane, then `g'` is elliptic regular in `G'_x(F)` and `t₁`, `t₂` are elliptic regular
in `T_x(F)` (`mem_ellRegSet_of_centProd_mem_ellRegSet`).  This is one direction of the
description of `Γ_ell(G_x)` as a product used in BP §11.1 (proof of Lemma 11.1.1, pp. 236–237,
`G_y = (G'_x)_{y'} × (G''_x)_{y''}`); the converse needs `y` close to `diag x` (otherwise a
regular element of `G_x` need not be regular in `G`) and is not stated here.

* `isSS_restrictFix_of_isSS_centProd`: `g'` is semisimple: `P(g'_W)` is `P(y_W)` on `W'_x`
  (`t₁` fixes `W'_x`), likewise on `V'_x`.
* `isLieAbelian_restrictFix_of_centProd`: `Φ : C(W'_x) × C(V'_x) → C(W) × C(V)` maps the
  centralizer of `g'` in `𝔤'_x` injectively into `𝔤_y` (`t₁`, `incl t₂` commute with the image of
  `Φ`, as they fix `W'_x` and `V'_x`).
* `isCompact_restrictFix_of_centProd_mem_ellRegSet`: `ι` maps the centralizer of `g'` into
  `Z_G(y)(F) ⊆ K · A_G(F)`; for `W`, `V` not hyperbolic planes `A_G(F)` is the scalar pairs,
  which are `ι` of the scalar pairs of `G'_x` (`fixEmbed_scalarPair`), central and in
  `A_{G'_x}(F)`.  No hypothesis on `W'_x`, `V'_x` is needed: if one of them is a hyperbolic plane,
  `A_{G'_x}` is only larger.
-/

noncomputable section

open Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

/-- **`g'` is semisimple** if `centProd (g', t₁, t₂)` is: `P(y_W)` restricted to `W'_x` is
`P(g'_W)` (`t₁` fixes `W'_x`), and `P(y_V)` restricted to `V'_x` is `P(g'_V)`. -/
theorem isSS_restrictFix_of_isSS_centProd {g' : ↥(d.restrictFix x hx).G}
    {t₁ t₂ : ↥(d.torusOf x)}
    (hy : IsSS F (((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient)) :
    IsSS F ((g' : (d.restrictFix x hx).ambientˣ) : (d.restrictFix x hx).ambient) := by
  have hW : Module.End.IsSemisimple (specP (d.restrictFix x hx).QW ((d.restrictFix x hx).fst g') :
      (Fin (d.restrictFix x hx).m → F) →ₗ[F] (Fin (d.restrictFix x hx).m → F)) := by
    have hyW : IsSS F (((d.fst (d.centProd hx (g', (t₁, t₂))) : ↥(GSpin d.QW)) :
        (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW) :=
      isSS_algHom (AlgHom.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hy
    have hS := isSemisimple_specP_of_isSS d.QW _ hyW
    rw [fst_centProd] at hS
    refine hS.of_injective (d.fixIsoW x).toLinearMap (d.fixIsoW_injective x) (Eq.symm ?_)
    refine LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply, map_mul, LinearEquiv.coe_coe, mul_apply_eq_comp]
    rw [QuadraticMap.Isometry.coe_toLinearMap, t₁.property.2 _ (d.fixIsoW_mem x w),
      specP_map_apply]
  have hV : Module.End.IsSemisimple (specP (d.restrictFix x hx).QV ((d.restrictFix x hx).snd g') :
      (d.restrictFix x hx).V →ₗ[F] (d.restrictFix x hx).V) := by
    have hyV : IsSS F (((d.snd (d.centProd hx (g', (t₁, t₂))) : ↥(GSpin d.QV)) :
        (CliffordAlgebra d.QV)ˣ) :
        CliffordAlgebra d.QV) :=
      isSS_algHom (AlgHom.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) hy
    have hS := isSemisimple_specP_of_isSS d.QV _ hyV
    rw [snd_centProd] at hS
    refine hS.of_injective (d.fixIsoV hx).toLinearMap
      (injective_of_isNondeg (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV) (Eq.symm ?_)
    refine LinearMap.ext fun v => ?_
    have hfix : specP d.QV (d.incl (t₂ : ↥(GSpin d.QW))) (d.fixIsoV hx v) = d.fixIsoV hx v := by
      rw [fixIsoV_apply, specP_incl_apply, t₂.property.2 _ (d.fixIsoW_mem x v.1)]
    simp only [LinearMap.comp_apply, map_mul, LinearEquiv.coe_coe, mul_apply_eq_comp]
    rw [QuadraticMap.Isometry.coe_toLinearMap, hfix, specP_map_apply]
  have h1 := isSS_of_isSemisimple_specP_baseChange (d.restrictFix x hx).nondeg _
    (IsomCent.isSemisimple_baseChange_algebraicClosure hW)
  have h2 := isSS_of_isSemisimple_specP_baseChange (d.restrictFix x hx).nondeg_QV _
    (IsomCent.isSemisimple_baseChange_algebraicClosure hV)
  have key : ((g' : (d.restrictFix x hx).ambientˣ) : (d.restrictFix x hx).ambient) =
      (((((d.restrictFix x hx).fst g' : ↥(GSpin (d.restrictFix x hx).QW)) :
        (CliffordAlgebra (d.restrictFix x hx).QW)ˣ) : CliffordAlgebra (d.restrictFix x hx).QW),
      ((((d.restrictFix x hx).snd g' : ↥(GSpin (d.restrictFix x hx).QV)) :
        (CliffordAlgebra (d.restrictFix x hx).QV)ˣ) : CliffordAlgebra (d.restrictFix x hx).QV)) :=
    rfl
  rw [key]
  have hmul : ∀ {A₁ A₂ : Type} [Ring A₁] [Algebra F A₁] [Ring A₂] [Algebra F A₂] (a : A₁)
      (b : A₂), LinearMap.mulLeft F (a, b) =
        (LinearMap.mulLeft F a).prodMap (LinearMap.mulLeft F b) := fun _ _ => by
    ext <;> simp
  rw [IsSS, hmul]
  exact h1.prodMap h2

/-- **The centralizer of `g'` in `𝔤'_x` is abelian** if `y = centProd (g', t₁, t₂)` has abelian
centralizer `𝔤_y`: `Φ = (C(fixIsoW), C(fixIsoV))` maps it injectively into `𝔤_y`. -/
theorem isLieAbelian_restrictFix_of_centProd {g' : ↥(d.restrictFix x hx).G}
    {t₁ t₂ : ↥(d.torusOf x)}
    (hy : IsLieAbelian ↥(lieCentralizer d.lie
      (((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) : d.ambient))) :
    IsLieAbelian ↥(lieCentralizer (d.restrictFix x hx).lie
      ((g' : (d.restrictFix x hx).ambientˣ) : (d.restrictFix x hx).ambient)) := by
  set y := d.centProd hx (g', (t₁, t₂))
  let Φ : (d.restrictFix x hx).ambient → d.ambient := fun Y =>
    (CliffordAlgebra.map (d.fixIsoW x) Y.1, CliffordAlgebra.map (d.fixIsoV hx) Y.2)
  have hmem : ∀ Y ∈ lieCentralizer (d.restrictFix x hx).lie
      ((g' : (d.restrictFix x hx).ambientˣ) : (d.restrictFix x hx).ambient),
      Φ Y ∈ lieCentralizer d.lie (((y : ↥d.G) : d.ambientˣ) : d.ambient) := by
    intro Y hY
    rw [mem_lieCentralizer] at hY
    obtain ⟨⟨hY1, hY2⟩, hYc⟩ := hY
    refine mem_lieCentralizer.2 ⟨⟨map_mem_gspin_of_isNondeg _ (d.restrictFix x hx).nondeg hY1,
      map_mem_gspin_of_isNondeg _ (d.restrictFix x hx).nondeg_QV hY2⟩, Prod.ext ?_ ?_⟩
    · have hy1 : (((y : ↥d.G) : d.ambientˣ) : d.ambient).1 =
          (((d.fst y : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := rfl
      have hc : Commute ((((d.restrictFix x hx).fst g' : ↥(GSpin (d.restrictFix x hx).QW)) :
          (CliffordAlgebra (d.restrictFix x hx).QW)ˣ) :
          CliffordAlgebra (d.restrictFix x hx).QW) Y.1 := congrArg Prod.fst hYc
      rw [Prod.fst_mul, Prod.fst_mul, hy1, fst_centProd]
      simp only [Subgroup.coe_mul, Units.val_mul, GSpin.coe_map]
      have ht := commute_cliffordMap_of_specP_eq (d.fixIsoW x)
        (g := (t₁ : ↥(GSpin d.QW))) (fun w => t₁.property.2 _ (d.fixIsoW_mem x w)) Y.1
      exact (hc.map (CliffordAlgebra.map (d.fixIsoW x))).mul_left ht
    · have hy2 : (((y : ↥d.G) : d.ambientˣ) : d.ambient).2 =
          (((d.snd y : ↥(GSpin d.QV)) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) := rfl
      have hc : Commute ((((d.restrictFix x hx).snd g' : ↥(GSpin (d.restrictFix x hx).QV)) :
          (CliffordAlgebra (d.restrictFix x hx).QV)ˣ) :
          CliffordAlgebra (d.restrictFix x hx).QV) Y.2 := congrArg Prod.snd hYc
      rw [Prod.snd_mul, Prod.snd_mul, hy2, snd_centProd]
      simp only [Subgroup.coe_mul, Units.val_mul, GSpin.coe_map]
      have ht := commute_cliffordMap_of_specP_eq (d.fixIsoV hx)
        (g := d.incl (t₂ : ↥(GSpin d.QW))) (fun v => by
          rw [fixIsoV_apply, specP_incl_apply, t₂.property.2 _ (d.fixIsoW_mem x v.1)]) Y.2
      exact (hc.map (CliffordAlgebra.map (d.fixIsoV hx))).mul_left ht
  rw [isLieAbelian_iff_forall_commute]
  intro Y₁ h₁ Y₂ h₂
  have h := isLieAbelian_iff_forall_commute.1 hy _ (hmem Y₁ h₁) _ (hmem Y₂ h₂)
  refine Prod.ext ?_ ?_
  · have h1 := congrArg Prod.fst h
    simp only [Φ, Prod.fst_mul, ← map_mul] at h1
    exact map_injective_of_injective _ (d.fixIsoW_injective x) h1
  · have h2 := congrArg Prod.snd h
    simp only [Φ, Prod.snd_mul, ← map_mul] at h2
    exact map_injective_of_injective _
      (injective_of_isNondeg _ (d.restrictFix x hx).nondeg_QV) h2

/-- **The centralizer of `g'` is compact modulo `A_{G'_x}(F)`** if `y = centProd (g', t₁, t₂)` is
elliptic regular and neither `W` nor `V` is a hyperbolic plane. -/
theorem isCompact_restrictFix_of_centProd_mem_ellRegSet (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {g' : ↥(d.restrictFix x hx).G} {t₁ t₂ : ↥(d.torusOf x)}
    (hy : d.centProd hx (g', (t₁, t₂)) ∈ ellipticRegularSet d.G d.lie d.AG) :
    IsCompact ((QuotientGroup.mk '' (Subgroup.centralizer ({g'} : Set ↥(d.restrictFix x hx).G) :
      Set ↥(d.restrictFix x hx).G)) :
        Set (↥(d.restrictFix x hx).G ⧸ (d.restrictFix x hx).AG)) := by
  obtain ⟨KG, hKG, hKGs⟩ := QuotientGroup.exists_isCompact_subset_image_mk (H := d.AG) hy.2
  have hA : IsCompact (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg ⁻¹' (d.fst '' KG)) :=
    (GSpin.isClosedEmbedding_map _ _).isCompact_preimage (hKG.image d.continuous_fst)
  have hB : IsCompact
      (GSpin.map (d.fixIsoV hx) (d.restrictFix x hx).nondeg_QV ⁻¹' (d.snd '' KG)) :=
    (GSpin.isClosedEmbedding_map _ _).isCompact_preimage (hKG.image d.continuous_snd)
  refine isCompact_image_mk_centralizer_of_forall_eq_mul _ _
    ((hA.prod hB).image (d.restrictFix x hx).continuous_pair) fun s hs => ?_
  have hmem : d.fixEmbed hx s ∈
      Subgroup.centralizer ({d.centProd hx (g', (t₁, t₂))} : Set ↥d.G) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have h1 : Commute (d.fixEmbed hx s) (d.fixEmbed hx g') := hs.map _
    have h2 := d.commute_fixEmbed_torusPairHom hx s (t₁, t₂)
    exact (h1.mul_right h2).eq
  obtain ⟨k, hk, hky⟩ := hKGs ⟨_, hmem, rfl⟩
  obtain ⟨p, hp, hpe⟩ := QuotientGroup.eq.1 hky
  have he : d.fixEmbed hx s = k * d.pair p := by rw [hpe]; group
  obtain ⟨hp1, hp2⟩ := hp
  rw [splitCentralGSpin, ite_eq_right_of_eq_false _ _ (eq_false hW)] at hp1
  rw [splitCentralGSpin, ite_eq_right_of_eq_false _ _ (eq_false hV)] at hp2
  obtain ⟨c₁, hc₁⟩ := hp1
  obtain ⟨c₂, hc₂⟩ := hp2
  have hp : d.pair p = d.fixEmbed hx ((d.restrictFix x hx).scalarPair c₁ c₂) := by
    rw [fixEmbed_scalarPair, scalarPair, hc₁, hc₂]
  set n' := (d.restrictFix x hx).scalarPair c₁ c₂
  have hk' : d.fixEmbed hx (s * n'⁻¹) = k := by
    rw [map_mul, map_inv, he, hp, mul_inv_cancel_right]
  refine ⟨s * n'⁻¹, ⟨((d.restrictFix x hx).fst (s * n'⁻¹), (d.restrictFix x hx).snd (s * n'⁻¹)),
    ⟨?_, ?_⟩, (d.restrictFix x hx).pair_fst_snd _⟩,
    n', (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂, fun r => ?_, by rw [inv_mul_cancel_right]⟩
  · exact ⟨k, hk, by rw [← hk', fst_fixEmbed]⟩
  · exact ⟨k, hk, by rw [← hk', snd_fixEmbed]⟩
  · exact Subtype.ext (Units.ext ((d.restrictFix x hx).scalarPair_commute c₁ c₂ _))

/-- **`g'` is elliptic regular in `G'_x(F)`** if `centProd (g', t₁, t₂)` is elliptic regular in
`G(F)` and neither `W` nor `V` is a hyperbolic plane. -/
theorem mem_ellRegSet_restrictFix_of_centProd_mem_ellRegSet (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) {g' : ↥(d.restrictFix x hx).G} {t₁ t₂ : ↥(d.torusOf x)}
    (hy : d.centProd hx (g', (t₁, t₂)) ∈ ellipticRegularSet d.G d.lie d.AG) :
    g' ∈ ellipticRegularSet (d.restrictFix x hx).G (d.restrictFix x hx).lie
      (d.restrictFix x hx).AG :=
  ⟨⟨d.isSS_restrictFix_of_isSS_centProd hx hy.1.1,
    d.isLieAbelian_restrictFix_of_centProd hx hy.1.2⟩,
    d.isCompact_restrictFix_of_centProd_mem_ellRegSet hx hW hV hy⟩

/-- **The components of an elliptic regular element of `G_x` are elliptic regular** (one
direction of the product description of `Γ_ell(G_x)`, BP Astérisque 418, (11.1.1), p. 234, and
the proof of Lemma 11.1.1, pp. 236–237): for `x` semisimple and `W`, `V` not hyperbolic planes,
if `centProd (g', t₁, t₂) = ι(g') · (t₁, incl t₂)` is elliptic regular in `G(F)`, then `g'` is
elliptic regular in `G'_x(F)` and `t₁`, `t₂` are elliptic regular in `T_x(F)`. -/
theorem mem_ellRegSet_of_centProd_mem_ellRegSet (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F (((x : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G} {t₁ t₂ : ↥(d.torusOf x)}
    (hy : d.centProd hx (g', (t₁, t₂)) ∈ ellipticRegularSet d.G d.lie d.AG) :
    g' ∈ ellipticRegularSet (d.restrictFix x hx).G (d.restrictFix x hx).lie
        (d.restrictFix x hx).AG ∧
      t₁ ∈ d.txEllRegSet x ∧ t₂ ∈ d.txEllRegSet x :=
  ⟨d.mem_ellRegSet_restrictFix_of_centProd_mem_ellRegSet hx hW hV hy,
    d.mem_txEllRegSet_fst_of_centProd_mem_ellRegSet hx hW hxss hy,
    d.mem_txEllRegSet_snd_of_centProd_mem_ellRegSet hx hV hxss hy⟩

end GGPData

end GSpinGGP
