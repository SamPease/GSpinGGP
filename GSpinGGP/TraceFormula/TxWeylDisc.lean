/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.WeylDiscAlgHom
import GSpinGGP.Foundations.WeylDiscDescent
import GSpinGGP.TraceFormula.TxSlices

/-!
# The Weyl discriminant of `G` on `diag T_x`

Let `x ∈ GSpin(W)(F)` be semisimple with `W'_x` nondegenerate, `T_x = torusOf x` with Lie algebra
`𝔱_x`, and `η = η_x^G` the Jacobian `y ↦ |det(1 − Ad y)|_{𝔤/𝔤_x}|_F` at `diag x`.

* `weylDisc_lieCentralizer_diag`: `D^{G_x}(diag t) = D^{T_x}(t)²`.
* `weylDisc_diag_eq`: `D^G(diag t) = η(diag t) D^{T_x}(t)²` where `η(diag t) ≠ 0`.
* `exists_nhds_descentJac_centProd_eq`: on small product good domains `η` is constant.
* `sqrt_weylDisc_diag_eq`: there, `D^G(diag t)^{1/2} = D^{T_x}(t) η(y)^{1/2}` for
  `y = centProd(g', t, t)`.

They compare the discriminants in the last step of the proof of Beuzart-Plessis, Astérisque 418,
Prop. 11.6.1 (pp. 251–252), where `G''_x = T_x × T_x`.
-/

noncomputable section

open CliffordAlgebra Filter Topology
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

section Unified

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

local notation "j" => CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)

/-- An element `D` of `gspin(V)` commuting with `x` and with `V'_x = W'_x ⊕ Z` is `j(Y)`, `Y ∈ 𝔱_x`,
up to an element commuting with `j(C(W))`: `ad_V D` kills `Z`, so (being skew) preserves `W`. -/
private theorem exists_mem_lieTx_commute_sub {D : CliffordAlgebra d.QV} (hD : D ∈ gspin d.QV)
    (hDx : Commute D (j ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)))
    (hDι : ∀ w ∈ fixedSub x, ∀ z, Commute D (ι d.QV (w, z))) :
    ∃ Y ∈ d.lieTx x, ∀ b, Commute (D - j Y) (j b) := by
  have hZ : ∀ z : d.Z, adV d.QV D (0, z) = 0 := fun z => by
    apply ι_injective d.QV
    rw [ι_adV hD, (hDι 0 (zero_mem _) z).eq, sub_self, map_zero]
  have hAR : ∀ v ∈ LinearMap.range (QuadraticMap.Isometry.inl d.QW d.QZ).toLinearMap,
      adV d.QV D v ∈ LinearMap.range (QuadraticMap.Isometry.inl d.QW d.QZ).toLinearMap := by
    rintro _ ⟨w, rfl⟩
    have h2 : (adV d.QV D (QuadraticMap.Isometry.inl d.QW d.QZ w)).2 = 0 := by
      refine (isNondeg_splitOddForm d.r d.ν.ne_zero).1 _ fun z => ?_
      have e := bform_adV hD (QuadraticMap.Isometry.inl d.QW d.QZ w) (0, z)
      rw [hZ z, map_zero, neg_zero] at e
      simpa [bform, QuadraticMap.associated_prod] using e
    exact ⟨_, Prod.ext rfl h2.symm⟩
  obtain ⟨Y, hY, hYc⟩ := exists_commute_map_sub_of_adV_mem_range _ d.nondeg hD hAR
  have hcomm : ∀ b, Commute D (j b) → Commute Y b := fun b hb => by
    have h : Commute (j Y) (j b) := by
      simpa using hb.sub_left (hYc b)
    exact d.inl_injective (by rw [map_mul, map_mul, h.eq])
  refine ⟨Y, mem_lieTx.2 ⟨hY, (hcomm _ hDx).eq, fun w hw => ?_⟩, hYc⟩
  apply ι_injective d.QW
  rw [ι_adV hY, map_zero, sub_eq_zero]
  refine (hcomm _ ?_).eq
  rw [CliffordAlgebra.map_apply_ι]
  exact hDι w hw 0

/-- **`D^{G_x}(diag t) = D^{T_x}(t)²`** for every `t ∈ T_x(F)` (Beuzart-Plessis, Astérisque 418,
proof of Prop. 11.6.1, pp. 250–252: `G_x = G'_x × T_x × T_x` up to centre, and `diag t` acts
trivially on `𝔤'_x`).  An `X ∈ 𝔤_x` is congruent to an element of `𝔱_x × 𝔱_x` modulo elements
commuting with `diag t` (`exists_commute_fixAmb_sub`), so `weylDisc_algHom_eq` applies to
`C(W) × C(W) → C(W) × C(V)`, and `weylDisc_prod` splits the result.

Unified (any local field); semisimplicity of `x` is not needed. -/
theorem weylDisc_lieCentralizer_diag (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (t : ↥(d.torusOf x)) :
    weylDisc (lieCentralizer d.lie (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient))
        ((d.diag (t : ↥(GSpin d.QW)) : ↥d.G) : d.ambientˣ) =
      weylDisc (d.lieTx x)
        ((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) ^ 2 := by
  set t' : (CliffordAlgebra d.QW)ˣ := ((t : ↥(GSpin d.QW)) : (CliffordAlgebra d.QW)ˣ)
  let Ψ : CliffordAlgebra d.QW × CliffordAlgebra d.QW →ₐ[F] d.ambient :=
    (AlgHom.id F (CliffordAlgebra d.QW)).prodMap j
  let 𝔱₂ : LieSubalgebra F (CliffordAlgebra d.QW × CliffordAlgebra d.QW) :=
    (d.lieTx x).comap (nonUnitalToLieHom (NonUnitalAlgHom.fst F _ _)) ⊓
      (d.lieTx x).comap (nonUnitalToLieHom (NonUnitalAlgHom.snd F _ _))
  have h𝔱₂ : ∀ X, X ∈ 𝔱₂ ↔ X.1 ∈ d.lieTx x ∧ X.2 ∈ d.lieTx x := fun _ => Iff.rfl
  set y := MulEquiv.prodUnits.symm (t', t')
  have hΨy : Units.map Ψ.toMonoidHom y = ((d.diag (t : ↥(GSpin d.QW)) : ↥d.G) : d.ambientˣ) :=
    Units.ext rfl
  have hfix : fixedSub x ≤ fixedSub (t : ↥(GSpin d.QW)) := fun w hw => by
    simpa [fixedSub, sub_eq_zero] using t.2.2 w hw
  have hconj : ∀ X ∈ d.lieTx x,
      (t' : CliffordAlgebra d.QW) * X * ((t'⁻¹ : (CliffordAlgebra d.QW)ˣ) : _) ∈ d.lieTx x :=
    fun X hX => conj_mem_lieTx t hX
  rw [← hΨy, weylDisc_algHom_eq Ψ (Function.injective_id.prodMap d.inl_injective) 𝔱₂ _ y,
    weylDisc_prod h𝔱₂ (y₁ := t') (y₂ := t') rfl rfl, sq, coe_txAmbEquiv]
  · exact fun Y hY => ⟨hconj _ hY.1, hconj _ hY.2⟩
  · intro Y hY
    have h1 := mem_lieTx.1 hY.1
    have h2 := mem_lieTx.1 hY.2
    exact mem_lieCentralizer.2 ⟨⟨h1.1, map_mem_gspin_of_isNondeg _ d.nondeg h2.1⟩,
      Prod.ext h1.2.1.symm ((map_mul j _ _).symm.trans
        ((congrArg j h2.2.1.symm).trans (map_mul j _ _)))⟩
  · -- `X = Φ Y' + C`, and `C ∈ 𝔱_x × j(𝔱_x)` modulo elements commuting with `diag t`
    intro X hX
    obtain ⟨hXl, hXx⟩ := mem_lieCentralizer.1 hX
    obtain ⟨Y', hY', hC⟩ := d.exists_commute_fixAmb_sub hx hXl hXx
    set ΦY := (CliffordAlgebra.map (d.fixIsoW x)).prodMap (CliffordAlgebra.map (d.fixIsoV hx)) Y'
    have hCl : X - ΦY ∈ d.lie := d.lie.sub_mem hXl
      ⟨map_mem_gspin_of_isNondeg _ (d.restrictFix x hx).nondeg hY'.1,
        map_mem_gspin_of_isNondeg _ (d.restrictFix x hx).nondeg_QV hY'.2⟩
    have hCx : Commute (X - ΦY) (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) :=
      (show Commute X _ from hXx.symm).sub_left (d.commute_fixAmb_of_fixedSub_le hx le_rfl Y').symm
    -- `X - Φ Y'` commutes with `W'_x` and `V'_x`
    have hCW : ∀ w ∈ fixedSub x, Commute (X - ΦY).1 (ι d.QW w) := fun w hw => by
      obtain ⟨u, rfl⟩ := d.fixIsoW_surj x hw
      have h := congrArg Prod.fst (hC (ι _ u, 0)).eq
      change _ * CliffordAlgebra.map (d.fixIsoW x) (ι _ u) =
        CliffordAlgebra.map (d.fixIsoW x) (ι _ u) * _ at h
      rwa [CliffordAlgebra.map_apply_ι] at h
    have hCV : ∀ w ∈ fixedSub x, ∀ z, Commute (X - ΦY).2 (ι d.QV (w, z)) := fun w hw z => by
      obtain ⟨u, rfl⟩ := d.fixIsoW_surj x hw
      have h := congrArg Prod.snd (hC (0, ι _ (u, z))).eq
      change _ * CliffordAlgebra.map (d.fixIsoV hx) (ι _ (u, z)) =
        CliffordAlgebra.map (d.fixIsoV hx) (ι _ (u, z)) * _ at h
      rwa [CliffordAlgebra.map_apply_ι] at h
    have hC1 : (X - ΦY).1 ∈ d.lieTx x := mem_lieTx.2 ⟨hCl.1, congrArg Prod.fst hCx.eq, fun w hw =>
      ι_injective d.QW (by rw [ι_adV hCl.1, map_zero, (hCW w hw).eq, sub_self])⟩
    obtain ⟨Y₂, hY₂, hY₂c⟩ :=
      exists_mem_lieTx_commute_sub hCl.2 (congrArg Prod.snd hCx.eq) hCV
    refine ⟨((X - ΦY).1, Y₂), ⟨hC1, hY₂⟩, ?_⟩
    have hΦt := d.commute_fixAmb_of_fixedSub_le hx hfix Y'
    have he : X - Ψ ((X - ΦY).1, Y₂) = ΦY + (0, (X - ΦY).2 - j Y₂) := by
      refine Prod.ext ?_ ?_
      · change X.1 - (X.1 - ΦY.1) = ΦY.1 + 0
        abel
      · change X.2 - j Y₂ = ΦY.2 + (X.2 - ΦY.2 - j Y₂)
        abel
    rw [he]
    exact (hΦt.add_right (Prod.ext (by simp) (hY₂c _).symm.eq)).eq

/-- **`D^G(diag t) = η_x^G(diag t) · D^{T_x}(t)²`** for `t ∈ T_x(F)` with `η_x^G(diag t) ≠ 0`
(`weylDisc_eq_descentJac_mul`, `weylDisc_lieCentralizer_diag`; Beuzart-Plessis, Astérisque 418,
proof of Prop. 11.6.1, p. 251).

Unified (any local field). -/
theorem weylDisc_diag_eq (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)) (t : ↥(d.torusOf x))
    (hη : descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
      ((d.diag (t : ↥(GSpin d.QW)) : ↥d.G) : d.ambientˣ) ≠ 0) :
    weylDisc d.lie ((d.diag (t : ↥(GSpin d.QW)) : ↥d.G) : d.ambientˣ) =
      descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
          ((d.diag (t : ↥(GSpin d.QW)) : ↥d.G) : d.ambientˣ) *
        weylDisc (d.lieTx x)
          ((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) ^ 2 := by
  rw [weylDisc_eq_descentJac_mul d.lie hη, weylDisc_lieCentralizer_diag hx]

end Unified

section Ultrametric

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- **`η_x^G` is constant on small product good domains**: `η_x^G(centProd(g', t₁, t₂)) =
η_x^G(diag x)` for `g' ∈ A_{G'_x}(F) Ω'`, `t₁, t₂ ∈ Ω''` (Beuzart-Plessis, Astérisque 418, §3.2,
p. 63, and proof of Prop. 11.6.1, p. 251).  `η_x^G` is locally constant on `Z_G(diag x)(F)` near
`diag x`, where it is nonzero; it is invariant under conjugation by `Z_G(diag x)(F)` and under
`A_G(F)`.

Non-archimedean by nature (`η_x^G` is locally constant only for ultrametric `F`); over `ℝ` and `ℂ`
use `weylDisc_diag_eq`, with `η_x^G` a smooth function. -/
theorem exists_nhds_descentJac_centProd_eq (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) :
    ∃ M ∈ 𝓝 (d.diag x), ∀ {M' : Set ↥(d.restrictFix x hx).G} {M'' : Set ↥(d.torusOf x)}
      {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)},
      d.IsDiagProductDomain hx M M' M'' Ω' Ω'' →
      ∀ g' ∈ ((d.restrictFix x hx).AG : Set _) * Ω', ∀ t₁ ∈ Ω'', ∀ t₂ ∈ Ω'',
        descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
            ((d.centProd hx (g', (t₁, t₂)) : ↥d.G) : d.ambientˣ) =
          descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
            ((d.diag x : ↥d.G) : d.ambientˣ) := by
  have hAd : ∀ g ∈ d.G, ∀ X ∈ d.lie.toSubmodule, conjAd F g X ∈ d.lie.toSubmodule :=
    fun g hg X hX => d.conj_mem_lie ⟨g, hg⟩ hX
  have hev := eventually_descentJac_eq_of_ne_zero d.lie hAd
    (y := ⟨d.diag x, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩)
    (descentJac_self_ne_zero (isSS_diag_of_isSS d hxss) (hAd _ (d.diag x).2))
  obtain ⟨M, hM, hMη⟩ := mem_nhds_subtype _ _ _ |>.1 hev
  refine ⟨M, hM, fun {M' M'' Ω' Ω''} hP => ?_⟩
  rintro _ ⟨a, ha, g₀, hg₀, rfl⟩ t₁ ht₁ t₂ ht₂
  obtain ⟨c₁, c₂, rfl⟩ := (d.restrictFix x hx).exists_eq_scalarPair_of_mem_AG hW' hV' ha
  have hmul : d.centProd hx ((d.restrictFix x hx).scalarPair c₁ c₂ * g₀, (t₁, t₂)) =
      d.scalarPair c₁ c₂ * d.centProd hx (g₀, (t₁, t₂)) := by
    rw [centProd_apply, centProd_apply, map_mul, fixEmbed_scalarPair, mul_assoc]
  change descentJac d.lie _ ((d.centProd hx (_ * g₀, (t₁, t₂)) : ↥d.G) : d.ambientˣ) = _
  rw [hmul, Subgroup.coe_mul,
    descentJac_central_mul d.lie (d.scalarPair_commute c₁ c₂)]
  have hy : d.centProd hx (g₀, (t₁, t₂)) ∈ d.centProdSet hx Ω' Ω'' :=
    ⟨(g₀, (t₁, t₂)), ⟨hg₀, ht₁, ht₂⟩, rfl⟩
  obtain ⟨k, hkx, hky⟩ := hP.small _ hy
  have hkx' : Commute k (d.diag x) := hkx
  have hkc : Commute (k * d.centProd hx (g₀, (t₁, t₂)) * k⁻¹) (d.diag x) :=
    (hkx'.mul_left (hP.isGoodDomain.commute _ hy)).mul_left hkx'.inv_left
  rw [← hMη (show (⟨_, Subgroup.mem_centralizer_singleton_iff.2 hkc.eq⟩ :
    ↥(Subgroup.centralizer ({d.diag x} : Set ↥d.G))) ∈ Subtype.val ⁻¹' M from hky)]
  exact (descentJac_conj d.lie (hAd _ k.2) (hAd _ (k⁻¹).2)
    (congrArg (fun u : ↥d.G => ((u : d.ambientˣ) : d.ambient)) hkx) _).symm

/-- **`D^G(diag t)^{1/2} = D^{T_x}(t) · η_x^G(centProd(g', t, t))^{1/2}`** on small product good
domains (Beuzart-Plessis, Astérisque 418, proof of Prop. 11.6.1, pp. 251–252): `weylDisc_diag_eq`
and `exists_nhds_descentJac_centProd_eq`, at `g'` and at `1`.  No regularity of `t` is assumed.

Non-archimedean by nature, as `exists_nhds_descentJac_centProd_eq`; real counterpart:
`weylDisc_diag_eq`. -/
theorem sqrt_weylDisc_diag_eq (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hW' : ¬ IsHypPlane (d.restrictFix x hx).QW) (hV' : ¬ IsHypPlane (d.restrictFix x hx).QV) :
    ∃ M ∈ 𝓝 (d.diag x), ∀ {M' : Set ↥(d.restrictFix x hx).G} {M'' : Set ↥(d.torusOf x)}
      {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)},
      d.IsDiagProductDomain hx M M' M'' Ω' Ω'' →
      ∀ g' ∈ ((d.restrictFix x hx).AG : Set _) * Ω', ∀ t ∈ Ω'',
        Real.sqrt (weylDisc d.lie ((d.diag (t : ↥(GSpin d.QW)) : ↥d.G) : d.ambientˣ)) =
          weylDisc (d.lieTx x) ((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) *
            Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ)
              ((d.centProd hx (g', (t, t)) : ↥d.G) : d.ambientˣ)) := by
  obtain ⟨M, hM, h⟩ := exists_nhds_descentJac_centProd_eq hx hxss hW' hV'
  refine ⟨M, hM, fun {M' M'' Ω' Ω''} hP g' hg' t ht => ?_⟩
  have h1 := h hP 1 ⟨1, one_mem _, 1, hP.one_mem_left, one_mul 1⟩ t ht t ht
  have hdiag : d.centProd hx (1, (t, t)) = d.diag (t : ↥(GSpin d.QW)) := by
    rw [centProd_apply, map_one, one_mul]; rfl
  rw [hdiag] at h1
  have hη := descentJac_self_ne_zero (isSS_diag_of_isSS d hxss)
    (fun X hX => d.conj_mem_lie (d.diag x) hX)
  rw [weylDisc_diag_eq hx t (h1 ▸ hη), h1, h hP g' hg' t ht t ht, mul_comm,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (weylDisc_nonneg _ _)]

end Ultrametric

end GGPData

end GSpinGGP
