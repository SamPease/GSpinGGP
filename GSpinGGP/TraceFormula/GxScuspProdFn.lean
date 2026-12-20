/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GxParabolic
import GSpinGGP.TraceFormula.GxThetaBP
import GSpinGGP.GGP.Levi

/-!
# Strong cuspidality on `G_x` of `1_{Ω_x} · (f' ⊗ f₁ ⊗ f₂)`

Let `x ∈ GSpin(W)(F)` be semisimple, so that `G_x = Z_G(diag x)` is the image of
`centProd : G'_x × T_x × T_x → G_x` (Beuzart-Plessis, Astérisque 418, §11.1, p. 234, (11.1.1)).
For `f'` strongly cuspidal on `G'_x(F)` and `f₁`, `f₂` strongly cuspidal on `T_x(F)`, the function
`φ = 1_{Ω_x} · prodFn f' f₁ f₂` is strongly cuspidal on `G_x(F)` in the sense of
`IsGxStronglyCuspidal` (BP §5.1, p. 108, for the group `G_x`), provided `Ω_x` is saturated along
the unipotent radicals: `p u ∈ Ω_x ↔ p ∈ Ω_x` for `p ∈ (P ∩ G_x)(F)`, `u ∈ (U ∩ G_x)(F)`.

Proof.  Fix `P = P_{F_W} × P_{F_V} ∋ diag x` with `G_x ⊄ P` and `p ∈ (P ∩ G_x)(F)`.
* `(U ∩ G_x)(F)` is the bijective image of `U'(F) × (T_x ∩ N_{F_W})(F) × (T_x ∩ N_{F''_V})(F)`
  under `centProd` (`exists_centProd_eq_of_mem_whittU`, `eq_one_of_centProd_eq_one`); by the
  open mapping theorem this is an isomorphism of topological groups, which carries the product of
  the Haar measures to a multiple of the Haar measure.
* Writing `p = centProd (g', t₁, t₂)`, `φ(p · centProd (u', v₁, v₂)) =
  1_{Ω_x}(p) f'(g' u') f₁(t₁ v₁) f₂(t₂ v₂)`, so the integral over `(U ∩ G_x)(F)` is a multiple of
  the product of the three integrals (Fubini).
* One of the three parabolic subgroups is proper (`isProperFlagPair_or_isTxProperFlag`), and the
  corresponding integral vanishes by strong cuspidality of `f'`, `f₁` or `f₂`.
-/

noncomputable section

open MeasureTheory Topology

namespace GSpinGGP

namespace GGPData

section LocallyConstant

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- **`1_{Ω_x} · prodFn f' f₁ f₂` is locally constant on `G_x(F)`**, for `Ω_x` open and closed
in `G_x(F)`. -/
theorem isLocallyConstant_indicator_prodFn_centralizer
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) {Ωx : Set ↥d.G}
    (hΩo : IsOpen (Subtype.val ⁻¹' Ωx : Set ↥(Subgroup.centralizer {d.diag x})))
    (hΩc : IsClosed (Subtype.val ⁻¹' Ωx : Set ↥(Subgroup.centralizer {d.diag x})))
    {χ' : CentralCharOn (d.restrictFix x hx)} {χW χV : Fˣ →* Circle}
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : IsChiEquivariant (d.restrictFix x hx) χ' f') (h₁ : d.IsTxChiEquivariant x χW f₁)
    (h₂ : d.IsTxChiEquivariant x χV f₂)
    (hχ : ∀ c₁ c₂ : Fˣ, χ'.toHom ⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ = χW c₁ * χV c₂)
    (hlc' : IsLocallyConstant f') (hlc₁ : IsLocallyConstant f₁) (hlc₂ : IsLocallyConstant f₂) :
    IsLocallyConstant fun g : ↥(Subgroup.centralizer {d.diag x}) =>
      Ωx.indicator (d.prodFn hx f' f₁ f₂) (g : ↥d.G) := by
  have e : (fun g : ↥(Subgroup.centralizer {d.diag x}) =>
      Ωx.indicator (d.prodFn hx f' f₁ f₂) (g : ↥d.G)) =
      (Subtype.val ⁻¹' Ωx : Set ↥(Subgroup.centralizer {d.diag x})).indicator
        fun g => d.prodFn hx f' f₁ f₂ (g : ↥d.G) := by
    funext g
    by_cases hg : (g : ↥d.G) ∈ Ωx
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (show g ∈ Subtype.val ⁻¹' Ωx from hg)]
    · rw [Set.indicator_of_notMem hg,
        Set.indicator_of_notMem (show g ∉ Subtype.val ⁻¹' Ωx from hg)]
  rw [e]
  exact isLocallyConstant_indicator_of_isClopen ⟨hΩc, hΩo⟩
    (isLocallyConstant_prodFn_centralizer hss hf' h₁ h₂ hχ hlc' hlc₁ hlc₂)

end LocallyConstant

section Integrable

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- For `φ` locally constant on `G_x(F)` with compact support in `G(F)`, `u ↦ φ(p u)` is
integrable on `(U ∩ G_x)(F)` (`p ∈ G_x(F)`): it is continuous with compact support, `U ∩ G_x`
being closed. -/
theorem integrable_whittU_inf_centralizer {φ : ↥d.G → ℂ}
    (hφlc : IsLocallyConstant fun z : ↥(Subgroup.centralizer {d.diag x}) => φ z)
    (hφc : HasCompactSupport φ) (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) {p : ↥d.G}
    (hp : p ∈ Subgroup.centralizer {d.diag x}) :
    haveI : LocallyCompactSpace ↥(d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}) :=
      (((d.isClosed_whittU FW FV).inter
        (Set.isClosed_centralizer {d.diag x}))).locallyCompactSpace
    Integrable (fun u : ↥(d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}) => φ (p * u))
      Measure.haar := by
  have hHc : IsClosed ((d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x} : Subgroup ↥d.G) :
      Set ↥d.G) := (d.isClosed_whittU FW FV).inter (Set.isClosed_centralizer {d.diag x})
  have : LocallyCompactSpace ↥(d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}) :=
    hHc.locallyCompactSpace
  have hcont : Continuous fun u : ↥(d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}) =>
      φ (p * u) :=
    hφlc.continuous.comp (((continuous_const.mul continuous_subtypeVal).subtype_mk
      fun u => (Subgroup.centralizer {d.diag x}).mul_mem hp u.2.2) :
      Continuous fun u : ↥(d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}) =>
        (⟨p * u, (Subgroup.centralizer {d.diag x}).mul_mem hp u.2.2⟩ :
          ↥(Subgroup.centralizer {d.diag x})))
  have hemb : IsClosedEmbedding
      fun u : ↥(d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}) => p * (u : ↥d.G) :=
    (Homeomorph.mulLeft p).isClosedEmbedding.comp hHc.isClosedEmbedding_subtypeVal
  exact hcont.integrable_of_hasCompactSupport (hφc.comp_isClosedEmbedding hemb)

end Integrable

section Vanishing

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- **The integral of `1_{Ω_x} · prodFn f' f₁ f₂` along `(U ∩ G_x)(F)` vanishes** when
`G_x ⊄ P` and `Ω_x` is saturated along `(U ∩ G_x)(F)` at `p`: the integral is a multiple of
`1_{Ω_x}(p) ∫ f'(g' u') du' ∫ f₁(t₁ v₁) dv₁ ∫ f₂(t₂ v₂) dv₂` (`p = centProd (g', t₁, t₂)`), and
one factor vanishes. -/
theorem integral_indicator_prodFn_eq_zero
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) {Ωx : Set ↥d.G}
    {χ' : CentralCharOn (d.restrictFix x hx)} {χW χV : Fˣ →* Circle}
    (hχ : ∀ c₁ c₂ : Fˣ, χ'.toHom ⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ = χW c₁ * χV c₂)
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf'e : IsChiEquivariant (d.restrictFix x hx) χ' f') (h₁e : d.IsTxChiEquivariant x χW f₁)
    (h₂e : d.IsTxChiEquivariant x χV f₂) (hf'sc : IsStronglyCuspidal (d.restrictFix x hx) f')
    (h₁sc : d.IsTxStronglyCuspidal x f₁) (h₂sc : d.IsTxStronglyCuspidal x f₂)
    {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV} (hP : d.diag x ∈ d.whittB FW FV)
    (hnot : ¬ Subgroup.centralizer {d.diag x} ≤ d.whittB FW FV) {p : ↥d.G}
    (hp : p ∈ d.whittB FW FV ⊓ Subgroup.centralizer {d.diag x})
    (hsat : ∀ u ∈ d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}, p * u ∈ Ωx ↔ p ∈ Ωx) :
    haveI : LocallyCompactSpace ↥(d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}) :=
      (((d.isClosed_whittU FW FV).inter
        (Set.isClosed_centralizer {d.diag x}))).locallyCompactSpace
    ∫ u : ↥(d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}),
      Ωx.indicator (d.prodFn hx f' f₁ f₂) (p * u) ∂Measure.haar = 0 := by
  set H := d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x} with hH
  have : LocallyCompactSpace ↥H :=
    (((d.isClosed_whittU FW FV).inter (Set.isClosed_centralizer {d.diag x}))).locallyCompactSpace
  -- `p = centProd (g', t₁, t₂)` with `g' ∈ P'`, `t₁ ∈ P_{F_W}`, `t₂ ∈ P_{F''_V}`
  obtain ⟨q, rfl⟩ : p ∈ (d.centProd hx).range := by rw [d.range_centProd hx hss]; exact hp.2
  obtain ⟨hq1, hq2, hq3⟩ := (centProd_mem_whittB_iff hss hP q).1 hp.1
  -- `U' × (T_x ∩ N_{F_W}) × (T_x ∩ N_{F''_V}) ≃ (U ∩ G_x)(F)`
  set U' := (d.restrictFix x hx).whittU (d.gxFlagW' hx FW) (d.gxFlagV' hx FV)
  set U₁ := d.txUnip x FW
  set U₂ := d.txUnip x (d.gxFlagT₂ x FV)
  have hmem : ∀ z : ↥U' × (↥U₁ × ↥U₂),
      d.centProd hx (U'.subtype.prodMap (U₁.subtype.prodMap U₂.subtype) z) ∈ H := fun z => by
    refine ⟨?_, by rw [← d.range_centProd hx hss]; exact ⟨_, rfl⟩⟩
    have e : U'.subtype.prodMap (U₁.subtype.prodMap U₂.subtype) z =
        ((z.1 : ↥(d.restrictFix x hx).G), 1) * ((1, (z.2.1 : ↥(d.torusOf x)), 1) *
          (1, 1, (z.2.2 : ↥(d.torusOf x)))) :=
      Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    rw [e, map_mul, map_mul]
    exact (d.whittU FW FV).mul_mem ((centProd_one_mem_whittU_iff hss hP _).2 z.1.2)
      ((d.whittU FW FV).mul_mem ((centProd_fst_mem_whittU_iff _).2 z.2.1.2)
        ((centProd_snd_mem_whittU_iff hss hP _).2 z.2.2.2))
  let Ψ : ↥U' × (↥U₁ × ↥U₂) →* ↥H :=
    ((d.centProd hx).comp (U'.subtype.prodMap (U₁.subtype.prodMap U₂.subtype))).codRestrict H
      hmem
  have hΨ : ∀ z, ((Ψ z : ↥H) : ↥d.G) =
      d.centProd hx ((z.1 : ↥(d.restrictFix x hx).G), (z.2.1 : ↥(d.torusOf x)),
        (z.2.2 : ↥(d.torusOf x))) := fun _ => rfl
  have hcont : Continuous Ψ :=
    ((d.continuous_centProd hx).comp (continuous_subtypeVal.prodMap
      (continuous_subtypeVal.prodMap continuous_subtypeVal))).subtype_mk _
  have hinj : Function.Injective Ψ := by
    refine (injective_iff_map_eq_one Ψ).2 fun z hz => ?_
    have h := eq_one_of_centProd_eq_one (hx := hx)
      (q := ((z.1 : ↥(d.restrictFix x hx).G), (z.2.1 : ↥(d.torusOf x)), (z.2.2 : ↥(d.torusOf x))))
      z.2.1.2 z.2.2.2 ((hΨ z).symm.trans (congrArg Subtype.val hz))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Prod.ext (Subtype.ext (congrArg (fun r => r.2.1) h))
        (Subtype.ext (congrArg (fun r => r.2.2) h)))
  have hsurj : Function.Surjective Ψ := fun u => by
    obtain ⟨q', h1, h2, h3, h4⟩ := exists_centProd_eq_of_mem_whittU hss hP u.2.1 u.2.2
    exact ⟨(⟨q'.1, h1⟩, ⟨q'.2.1, h2⟩, ⟨q'.2.2, h3⟩), Subtype.ext h4⟩
  have : LocallyCompactSpace ↥U' :=
    ((d.restrictFix x hx).isClosed_whittU _ _).locallyCompactSpace
  have hopen : IsOpenMap Ψ := Ψ.isOpenMap_of_sigmaCompact hsurj hcont
  let h := (Equiv.ofBijective Ψ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen
  let e : ↥U' × (↥U₁ × ↥U₂) ≃ₜ* ↥H :=
    { MulEquiv.ofBijective Ψ ⟨hinj, hsurj⟩ with
      continuous_toFun := hcont
      continuous_invFun := h.symm.continuous }
  -- `∫_{U ∩ G_x} = c⁻¹ ∫_{U' × U₁ × U₂}` and the Haar measure of the product
  set Φ : ↥H → ℂ := fun u => Ωx.indicator (d.prodFn hx f' f₁ f₂) (d.centProd hx q * u) with hΦ
  have hcme := integral_comp_cme e Φ
  have hc : (haarFactor e : ℝ) ≠ 0 := (NNReal.coe_pos.2 (haarFactor_pos e)).ne'
  set μ : Measure (↥U' × (↥U₁ × ↥U₂)) := (Measure.haar : Measure ↥U').prod
    ((Measure.haar : Measure ↥U₁).prod (Measure.haar : Measure ↥U₂)) with hμdef
  have : MeasurableMul ↥U' := inferInstance
  have : MeasurableMul ↥U₁ := inferInstance
  have : MeasurableMul ↥U₂ := inferInstance
  have : MeasurableMul (↥U₁ × ↥U₂) := inferInstance
  have : μ.IsHaarMeasure := by rw [hμdef]; infer_instance
  have hμ : (Measure.haar : Measure (↥U' × (↥U₁ × ↥U₂))) =
      Measure.haarScalarFactor Measure.haar μ • μ := Measure.isMulLeftInvariant_eq_smul _ _
  -- the integrand on `U' × U₁ × U₂`
  have hΦe : ∀ z : ↥U' × (↥U₁ × ↥U₂), Φ (e z) =
      Ωx.indicator (fun _ => (1 : ℂ)) (d.centProd hx q) * (f' (q.1 * (z.1 : _)) *
        (f₁ (q.2.1 * (z.2.1 : ↥(d.torusOf x))) * f₂ (q.2.2 * (z.2.2 : ↥(d.torusOf x))))) := by
    intro z
    have hz : ((e z : ↥H) : ↥d.G) = d.centProd hx ((z.1 : ↥(d.restrictFix x hx).G),
        (z.2.1 : ↥(d.torusOf x)), (z.2.2 : ↥(d.torusOf x))) := rfl
    simp only [hΦ]
    by_cases hpΩ : d.centProd hx q ∈ Ωx
    · rw [Set.indicator_of_mem ((hsat _ (e z).2).2 hpΩ), Set.indicator_of_mem hpΩ, one_mul, hz,
        ← map_mul, prodFn_centProd hf'e h₁e h₂e hχ, mul_assoc]
      rfl
    · rw [Set.indicator_of_notMem (mt (hsat _ (e z).2).1 hpΩ), Set.indicator_of_notMem hpΩ,
        zero_mul]
  have h0 : ∫ z, Φ (e z) ∂μ = 0 := by
    simp_rw [hΦe]
    rw [integral_const_mul, hμdef, integral_prod_mul (fun a : ↥U' => f' (q.1 * (a : _)))
      (fun b : ↥U₁ × ↥U₂ => f₁ (q.2.1 * (b.1 : ↥(d.torusOf x))) *
        f₂ (q.2.2 * (b.2 : ↥(d.torusOf x)))),
      integral_prod_mul (fun a : ↥U₁ => f₁ (q.2.1 * (a : ↥(d.torusOf x))))
        (fun b : ↥U₂ => f₂ (q.2.2 * (b : ↥(d.torusOf x))))]
    rcases isProperFlagPair_or_isTxProperFlag hss hP hnot with h | h | h
    · rw [show ∫ a : ↥U', f' (q.1 * (a : _)) ∂Measure.haar = 0 from (hf'sc _ _ h q.1 hq1).2]
      simp
    · rw [show ∫ a : ↥U₁, f₁ (q.2.1 * (a : _)) ∂Measure.haar = 0 from
        (h₁sc FW h q.2.1 (mem_txParabolic.2 hq2)).2]
      simp
    · rw [show ∫ a : ↥U₂, f₂ (q.2.2 * (a : _)) ∂Measure.haar = 0 from
        (h₂sc _ h q.2.2 (mem_txParabolic.2 hq3)).2]
      simp
  rw [hμ, integral_smul_nnreal_measure, h0, smul_zero] at hcme
  exact (smul_eq_zero.1 hcme.symm).resolve_left hc

end Vanishing

section Main

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **`1_{Ω_x} · (f' ⊗ f₁ ⊗ f₂)` is strongly cuspidal on `G_x(F)`** (BP §5.1, p. 108, for the
group `G_x`), for `f' ∈ 𝒞_scusp(G'_x)`, `f₁`, `f₂` strongly cuspidal on `T_x(F)` with matching
central characters, `Ω_x` a good domain at `diag x` and `1_{Ω_x} · prodFn f' f₁ f₂` compactly
supported, provided `Ω_x` is saturated along the unipotent radicals (`hsat`).  This is the
`hφsc` hypothesis of `bp_prop_5_7_1_diag` for `φ = 1_{Ω_x} · prodFn f' f₁ f₂`.

The saturation `hsat` holds for every good domain; open, closed and `G_x(F)`-invariant suffice.
Write `P ∩ G_x = M_x U_x` with `M_x` the centralizer of a cocharacter `λ` of `G_x` contracting
`U_x = U ∩ G_x`, and `p = m n` (`m ∈ M_x(F)`, `n ∈ U_x(F)`).  As `|t| → 0`, both
`λ(t) p λ(t)⁻¹` and `λ(t) (p u) λ(t)⁻¹` tend to `m`; a closed invariant set containing `p` or
`p u` contains `m`, and an open invariant set containing `m` contains `p` and `p u`.  This is the
fact of BP p. 108 that multiplication by an invariant function preserves strong cuspidality, read
there off the form `∫ f(u⁻¹ m u) du` of `f^P`.  Here `hsat` is a hypothesis; it is derived for
every good domain in `TraceFormula/GxSaturation.lean`
(`isGxStronglyCuspidal_indicator_prodFn_of_isGoodDomain`). -/
theorem isGxStronglyCuspidal_indicator_prodFn (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {Ωx : Set ↥d.G} (hgood : IsGoodDomain d.G d.lie (d.diag x) Ωx)
    (hsat : ∀ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV), d.diag x ∈ d.whittB FW FV →
      ¬ Subgroup.centralizer {d.diag x} ≤ d.whittB FW FV →
      ∀ p ∈ d.whittB FW FV ⊓ Subgroup.centralizer {d.diag x},
        ∀ u ∈ d.whittU FW FV ⊓ Subgroup.centralizer {d.diag x}, p * u ∈ Ωx ↔ p ∈ Ωx)
    {χ' : CentralCharOn (d.restrictFix x hx)} {χW χV : Fˣ →* Circle}
    (hχ : ∀ c₁ c₂ : Fˣ, χ'.toHom ⟨(d.restrictFix x hx).scalarPair c₁ c₂,
      (d.restrictFix x hx).scalarPair_mem_AG c₁ c₂⟩ = χW c₁ * χV c₂)
    {f' : ↥(d.restrictFix x hx).G → ℂ} {f₁ f₂ : ↥(d.torusOf x) → ℂ}
    (hf' : f' ∈ ScuspTestFn (d.restrictFix x hx) χ') (h₁ : f₁ ∈ d.TxScuspTestFn x χW)
    (h₂ : f₂ ∈ d.TxScuspTestFn x χV)
    (hφc : HasCompactSupport (Ωx.indicator (d.prodFn hx f' f₁ f₂))) :
    d.IsGxStronglyCuspidal x (Ωx.indicator (d.prodFn hx f' f₁ f₂)) := by
  intro FW FV hP hnot p hp
  exact ⟨integrable_whittU_inf_centralizer
      (isLocallyConstant_indicator_prodFn_centralizer hxss hgood.isOpen hgood.isClosed hf'.2.1
        h₁.2.1 h₂.2.1 hχ hf'.1 h₁.1 h₂.1) hφc FW FV hp.2,
    integral_indicator_prodFn_eq_zero hxss hχ hf'.2.1 h₁.2.1 h₂.2.1 hf'.2.2.2 h₁.2.2.2 h₂.2.2.2
      hP hnot hp (hsat FW FV hP hnot p hp)⟩

end Main

end GGPData

end GSpinGGP
