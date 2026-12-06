/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.FixMulTorus
import GSpinGGP.TraceFormula.TorusDescent

/-!
# A descent domain near a semisimple element of `GSpin(W)`

Ingredients for the semisimple descent of Thesis Prop 12.1.1(i) (BP Astérisque 418, Prop 11.2.1,
§11.1–11.2, pp. 233–243, with the `G`-good neighbourhoods of BP §3.2, pp. 61–62).

* `exists_nhds_fixedSub_eq`: `W'_u = W'_x` for `u ∈ T_x` near `x`.
* `isGammaElt_of_isGammaElt_fixMap_mul`, `isGammaElt_of_conj_fixMap_mul`: if `μ(y') u` (or a
  conjugate of it modulo scalars) is in `Γ(G,H)`, with `u ∈ T_x`, `W'_u = W'_x` and
  `Z(μ(y') u) ⊆ Z(x)`, then `u` is in `Γ(G,H)`.
-/

noncomputable section

open Filter Topology Module CliffordAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
variable (d : GGPData F)

/-- **`W'_u = W'_x` for `u ∈ T_x` near `x`** (`x` semisimple).  For `u ∈ T_x`, `P(u) − 1` kills
`W'_x` and preserves `W''_x`; its restriction to `W''_x` depends continuously on `u` and is
invertible at `x`, hence near `x`, and then `ker(P(u) − 1) = W'_x`. -/
theorem exists_nhds_fixedSub_eq {x : ↥(GSpin d.QW)}
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW)) :
    ∃ U ∈ 𝓝 x, ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x := by
  set P : ↥(GSpin d.QW) → Module.End F (Fin d.m → F) :=
    fun g => (specP d.QW g : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) with hPdef
  set M := movedSub x with hM
  have hdisj : fixedSub x ⊓ M = ⊥ := fixedSub_inf_movedSub_of_isSS x hss
  have hcompl : IsCompl (fixedSub x) M := isCompl_fixedSub_movedSub x hdisj
  set π : (Fin d.m → F) →ₗ[F] M := M.projectionOnto (fixedSub x) hcompl.symm
  have hπ : ∀ w : M, π w = w := Submodule.projectionOnto_apply_left hcompl.symm
  set δ : ↥(GSpin d.QW) → F := fun u => LinearMap.det (π ∘ₗ (P u - 1) ∘ₗ M.subtype)
    with hδdef
  have hδc : Continuous δ :=
    (continuous_det_comp_comp_subtype M π).comp
      ((continuous_specP_toEnd continuous_id).sub continuous_const)
  have hmaps : ∀ u ∈ d.torusOf x, ∀ v ∈ M, (P u - 1) v ∈ M := fun u hu v hv => by
    have := d.movedSub_le_of_mem_torusOf hss hu ⟨v, rfl⟩
    exact this
  have hδ : ∀ (u) (hu : u ∈ d.torusOf x), δ u = LinearMap.det ((P u - 1).restrict (hmaps u hu)) :=
    fun u hu => by rw [hδdef]; exact congrArg _ (comp_comp_subtype_eq_restrict hπ _)
  have hx0 : δ x ≠ 0 := by
    rw [hδ x (d.self_mem_torusOf x), Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
      eq_bot_iff]
    intro w hw
    have hw' : (P x - 1) (w : Fin d.m → F) = 0 := congrArg Subtype.val hw
    have : (w : Fin d.m → F) ∈ fixedSub x ⊓ M := ⟨hw', w.property⟩
    rw [hdisj, Submodule.mem_bot] at this
    exact (Submodule.mem_bot F).mpr (Subtype.ext this)
  refine ⟨_, hδc.continuousAt.eventually_ne hx0, fun u hu0 hu => ?_⟩
  have hu0' : δ u ≠ 0 := hu0
  rw [hδ u hu] at hu0'
  have hinj : Function.Injective ((P u - 1).restrict (hmaps u hu)) := by
    rw [← LinearMap.ker_eq_bot, ← not_not (a := _ = ⊥), ← Ne,
      ← LinearMap.det_eq_zero_iff_ker_ne_bot]
    exact hu0'
  have hfix : ∀ a ∈ fixedSub x, (P u - 1) a = 0 := fun a ha => by
    have : specP d.QW u a = a := hu.2 a ha
    simp [hPdef, this]
  refine le_antisymm (fun v hv => ?_) (fun a ha => ?_)
  · have hv0 : (P u - 1) v = 0 := by
      have : specP d.QW u v = v := by simpa [fixedSub, sub_eq_zero] using hv
      simp [hPdef, this]
    have hvs : v ∈ fixedSub x ⊔ M := hcompl.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, m, hm, rfl⟩ := Submodule.mem_sup.mp hvs
    have hm0 : (P u - 1) m = 0 := by
      rw [map_add, hfix a ha, zero_add] at hv0; exact hv0
    have : (⟨m, hm⟩ : M) = 0 := hinj (by
      apply Subtype.ext
      simp only [LinearMap.restrict_apply, map_zero, Submodule.coe_zero]
      exact hm0)
    have hm' : m = 0 := congrArg Subtype.val this
    rw [hm', add_zero]; exact ha
  · have : specP d.QW u a = a := hu.2 a ha
    simpa [fixedSub, sub_eq_zero] using this

variable {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

set_option quotPrecheck false in
local notation "μ" => GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg

/-- **`u ∈ Γ(G,H)` if `μ(y') u ∈ Γ(G,H)`**, for `u ∈ T_x` with `W'_u = W'_x` and
`Z(μ(y') u) ⊆ Z(x)` (cf. BP Astérisque 418, Lemma 11.1.1, p. 235).  `T_u ⊆ T_{μ(y') u}`: an
element of `T_u` fixes `W'_x`, so commutes with `μ(y')`, and fixes
`W'_{μ(y') u} = μ(W'_{y'}) ⊆ W'_x`.  Hence `u` is semisimple (`isSS_of_mem_torusOf`) and `T_u` is
commutative; then `T_{μ(y') u} = μ(T'_{y'}) · T_u` (`torusOf_fixMap_mul_gen`), and
`T'_{y'}/A' × T_u/A → T_{μ(y') u}/A` is a continuous bijective homomorphism from a σ-compact group
onto a compact one, hence a homeomorphism, so `T_u/A` is compact. -/
theorem isGammaElt_of_isGammaElt_fixMap_mul
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (y' : ↥(GSpin (d.restrictFix x hx).QW)) {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x)
    (hcent : ∀ g : ↥(GSpin d.QW), g * (μ y' * u) = (μ y' * u) * g → g * x = x * g)
    (hΓ : d.IsGammaElt (μ y' * u)) : d.IsGammaElt u := by
  have hTut : d.torusOf u ≤ d.torusOf (μ y' * u) := by
    intro s hs
    have hsfix : ∀ v ∈ fixedSub x, specP d.QW s v = v := fun v hv => hs.2 v (hfu ▸ hv)
    have hsμ : Commute s (μ y') :=
      GSpin.commute_map_of_specP_eq _ _ (fun w => hsfix _ (d.fixIsoW_mem x w)) y'
    have hsu : Commute s u := Subgroup.mem_centralizer_singleton_iff.mp hs.1
    refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr (hsμ.mul_right hsu), fun v hv => ?_⟩
    obtain ⟨w, -, rfl⟩ := d.exists_eq_fixIsoW_of_mem_fixedSub_fixMap_mul hx y' hu hfu hv
    exact hsfix _ (d.fixIsoW_mem x w)
  have hus : IsSS F (((u : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW) :=
    isSS_of_mem_torusOf d hΓ (hTut (d.self_mem_torusOf u))
  have hTuc : ∀ a ∈ d.torusOf u, ∀ b ∈ d.torusOf u, Commute a b := fun a ha b hb =>
    hΓ.2.1 a (hTut ha) b (hTut hb)
  refine ⟨hus, hTuc, ?_⟩
  have hT := d.torusOf_fixMap_mul_gen hx hss y' hu hfu hus hTuc hcent
  have hTu : d.torusOf u ≤ d.torusOf x := by
    intro t ht
    have hxu : x ∈ d.torusOf u := ⟨Subgroup.mem_centralizer_singleton_iff.mpr
      (Subgroup.mem_centralizer_singleton_iff.mp hu.1).symm, fun v hv => by
        rw [hfu] at hv; exact (_root_.GSpinGGP.mem_fixedSub_iff x v).mp hv⟩
    refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr (hTuc t ht x hxu).symm.eq.symm, ?_⟩
    rw [← hfu]
    exact ht.2
  obtain ⟨Φ, hc, hbij, -⟩ :=
    d.exists_torusQuotHom_fixMap_sup hx ((d.restrictFix x hx).torusOf y') hTu
  have : CompactSpace
      (d.TorusQuot (((d.restrictFix x hx).torusOf y').map μ ⊔ d.torusOf u)) := by
    rw [← hT]; exact hΓ.2.2
  have := d.t2Space_torusQuot (((d.restrictFix x hx).torusOf y').map μ ⊔ d.torusOf u)
  have : SigmaCompactSpace ↥((d.restrictFix x hx).torusOf y') :=
    sigmaCompactSpace_torusOf (d := d.restrictFix x hx) y'
  have : SigmaCompactSpace ↥(d.torusOf u) := sigmaCompactSpace_torusOf u
  have : SigmaCompactSpace ((d.restrictFix x hx).TorusQuot ((d.restrictFix x hx).torusOf y')) :=
    isSigmaCompact_univ_iff.mp (by
      rw [← Set.range_eq_univ.mpr (QuotientGroup.mk_surjective
        (s := (d.restrictFix x hx).scalarsIn ((d.restrictFix x hx).torusOf y')))]
      exact isSigmaCompact_range QuotientGroup.continuous_mk)
  have : SigmaCompactSpace (d.TorusQuot (d.torusOf u)) :=
    isSigmaCompact_univ_iff.mp (by
      rw [← Set.range_eq_univ.mpr (QuotientGroup.mk_surjective (s := d.scalarsIn (d.torusOf u)))]
      exact isSigmaCompact_range QuotientGroup.continuous_mk)
  have hopen : IsOpenMap Φ := Φ.isOpenMap_of_sigmaCompact hbij.2 hc
  let h := (Equiv.ofBijective Φ hbij).toHomeomorphOfContinuousOpen hc hopen
  have := h.symm.compactSpace
  exact Function.Surjective.compactSpace _root_.continuous_snd
    (Prod.snd_surjective (α := (d.restrictFix x hx).TorusQuot ((d.restrictFix x hx).torusOf y')))

/-- **`u ∈ Γ(G,H)` if a conjugate of `μ(y') u` modulo scalars is in `Γ(G,H)`**: the form of
`isGammaElt_of_isGammaElt_fixMap_mul` used for class sums. -/
theorem isGammaElt_of_conj_fixMap_mul
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW))
    (y' : ↥(GSpin (d.restrictFix x hx).QW)) {u : ↥(GSpin d.QW)} (hu : u ∈ d.torusOf x)
    (hfu : fixedSub u = fixedSub x)
    (hcent : ∀ g : ↥(GSpin d.QW), g * (μ y' * u) = (μ y' * u) * g → g * x = x * g)
    {t : ↥(GSpin d.QW)} (ht : d.IsGammaElt t) (g : ↥(GSpin d.QW)) (c : Fˣ)
    (hgt : g * t * g⁻¹ = μ y' * u * scalarGSpin d.QW c) : d.IsGammaElt u := by
  refine d.isGammaElt_of_isGammaElt_fixMap_mul hx hss y' hu hfu hcent ?_
  have h1 := d.isGammaElt_conj ht g
  rw [hgt, ← (scalarGSpin_commute d.QW c _).eq] at h1
  exact (isGammaElt_scalar_mul_iff d c _).mp h1

end GGPData

end GSpinGGP
