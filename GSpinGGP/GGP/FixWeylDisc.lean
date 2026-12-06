/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.SemisimpleNbhd
import GSpinGGP.GGP.LeviLie
import GSpinGGP.Foundations.WeylDiscNear

/-!
# The Weyl discriminant at `μ(y') u` near a semisimple `x`

For a semisimple `x ∈ GSpin(W)(F)` with `W'_x` nondegenerate, write `μ : GSpin(W'_x) → GSpin(W)`
for the embedding induced by `W'_x ↪ W`.  Near `(1, x)`, for `u ∈ T_x`,
`D^G(diag(μ(y') u)) = D^{G'_x}(diag' y') · D^G(diag u)` (`exists_nhds_weylDisc_fixMap_mul`;
`F` non-archimedean).  The non-archimedean hypothesis is essential: `|det(1 − Ad)|` on the
complement is locally constant only for ultrametric `F`.  Ingredient for
`D^{G_x}(y) = D^{G'_x}(y')·D^{G''_x}(y'')` and `η_{x,G}`, Thesis (6.5.12)–(6.5.13); BP (11.2.11).

* `commute_fixAmb_of_fixedSub_le`: `diag g` commutes with the image of
  `C(W'_x) × C(V'_x) → C(W) × C(V)` when `g` fixes `W'_x` pointwise;
* `exists_commute_fixAmb_sub`: `𝔤_x = Φ(𝔤'_x) + (elements commuting with that image)`;
* `coe_diag_fixMap_mul`: `diag(μ(y') u) = Φ(diag' y') · diag u` in `(C(W) × C(V))ˣ`.
-/

noncomputable section

open Filter Topology CliffordAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

set_option quotPrecheck false in
/-- The algebra map `C(W'_x) × C(V'_x) → C(W) × C(V)` induced by `W'_x ↪ W`, `V'_x ↪ V`. -/
local notation "Φ" =>
  (CliffordAlgebra.map (GGPData.fixIsoW _ x)).prodMap (CliffordAlgebra.map (GGPData.fixIsoV _ hx))

/-- `Φ` is injective (`W'_x`, `V'_x` nondegenerate). -/
theorem fixAmb_injective : Function.Injective Φ := fun _ _ h =>
  Prod.ext (map_injective_of_injective _ (injective_of_isNondeg _ (d.restrictFix x hx).nondeg)
      congr($h.1))
    (map_injective_of_injective _ (injective_of_isNondeg _ (d.restrictFix x hx).nondeg_QV)
      congr($h.2))

/-- `diag g` commutes with the image of `C(W'_x) × C(V'_x)` when `g` fixes `W'_x` pointwise. -/
theorem commute_fixAmb_of_fixedSub_le {g : ↥(GSpin d.QW)} (hg : fixedSub x ≤ fixedSub g)
    (b : (d.restrictFix x hx).ambient) :
    Commute (((d.diag g : ↥d.G) : d.ambientˣ) : d.ambient) (Φ b) := by
  have hfix : ∀ w, specP d.QW g (d.fixIsoW x w) = d.fixIsoW x w := fun w => by
    have := hg (d.fixIsoW_mem x w)
    simpa [fixedSub, sub_eq_zero] using this
  refine Prod.ext (commute_cliffordMap_of_specP_eq (d.fixIsoW x) (g := g) hfix b.1).eq
    (commute_cliffordMap_of_specP_eq (d.fixIsoV hx) (g := d.incl g) (fun v => ?_) b.2).eq
  have hmem : ((d.fixIsoW x v.1, v.2) : d.V) ∈ fixedSub (d.incl g) :=
    (d.mem_fixedSub_incl_iff g _ _).mpr (hg (d.fixIsoW_mem x v.1))
  simpa [fixedSub, sub_eq_zero] using hmem

/-- **`𝔤_x = Φ(𝔤'_x) + 𝔠`**: an element of `𝔤` commuting with `diag x` is `Φ(Y) + C` with
`Y ∈ 𝔤'_x` and `C` commuting with the image `Φ(C(W'_x) × C(V'_x))`.  `ad_V X_W` commutes with
`P(x)`, so preserves `W'_x = im(W'_x ↪ W)`; likewise for `V'_x`
(`exists_commute_map_sub_of_adV_mem_range`). -/
theorem exists_commute_fixAmb_sub {X : d.ambient} (hX : X ∈ d.lie)
    (hc : (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient) * X =
      X * (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient)) :
    ∃ Y ∈ (d.restrictFix x hx).lie, ∀ b, Commute (X - Φ Y) (Φ b) := by
  have hcW : ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * X.1 =
      X.1 * ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := congr($hc.1)
  have hcV : ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) * X.2 =
      X.2 * ((d.incl x : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) := congr($hc.2)
  have hRW : ∀ v ∈ LinearMap.range (d.fixIsoW x).toLinearMap,
      adV d.QW X.1 v ∈ LinearMap.range (d.fixIsoW x).toLinearMap := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨w', hw'⟩ := d.fixIsoW_surj x
      (adV_mem_fixedSub_of_commute d.nondeg x hX.1 hcW (d.fixIsoW_mem x w))
    exact ⟨w', hw'⟩
  have hRV : ∀ v ∈ LinearMap.range (d.fixIsoV hx).toLinearMap,
      adV d.QV X.2 v ∈ LinearMap.range (d.fixIsoV hx).toLinearMap := by
    rintro _ ⟨v, rfl⟩
    have hmem : (d.fixIsoV hx v : d.V) ∈ fixedSub (d.incl x) :=
      (d.mem_fixedSub_incl_iff x _ _).mpr (d.fixIsoW_mem x v.1)
    have h2 := adV_mem_fixedSub_of_commute d.nondeg_QV (d.incl x) hX.2 hcV hmem
    have h1 : (adV d.QV X.2 (d.fixIsoV hx v)).1 ∈ fixedSub x :=
      (d.mem_fixedSub_incl_iff x _ (adV d.QV X.2 (d.fixIsoV hx v)).2).mp h2
    obtain ⟨p', hp'⟩ := d.fixIsoW_surj x h1
    exact ⟨(p', (adV d.QV X.2 (d.fixIsoV hx v)).2), Prod.ext hp' rfl⟩
  obtain ⟨YW, hYW, hW⟩ := exists_commute_map_sub_of_adV_mem_range (d.fixIsoW x)
    (d.restrictFix x hx).nondeg hX.1 hRW
  obtain ⟨YV, hYV, hV⟩ := exists_commute_map_sub_of_adV_mem_range (d.fixIsoV hx)
    (d.restrictFix x hx).nondeg_QV hX.2 hRV
  exact ⟨(YW, YV), ⟨hYW, hYV⟩, fun b => Prod.ext (hW b.1).eq (hV b.2).eq⟩

/-- **`diag(μ(y') u) = Φ(diag' y') · diag u`** in `(C(W) × C(V))ˣ`
(`incl ∘ μ = C(W'_x ⊕ Z ↪ V) ∘ incl'`, `incl_map_fixIsoW`). -/
theorem coe_diag_fixMap_mul (y' : ↥(GSpin (d.restrictFix x hx).QW)) (u : ↥(GSpin d.QW)) :
    ((d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) : ↥d.G) :
        d.ambientˣ) =
      Units.map (Φ).toMonoidHom
          (((d.restrictFix x hx).diag y' : ↥(d.restrictFix x hx).G) :
            (d.restrictFix x hx).ambientˣ) *
        ((d.diag u : ↥d.G) : d.ambientˣ) := by
  rw [map_mul, Subgroup.coe_mul]
  congr 1
  refine Units.ext (Prod.ext rfl ?_)
  exact congrArg (fun g : GSpin d.QV => ((g : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV))
    (d.incl_map_fixIsoW hx y')

/-- **`D^G(diag(μ(y') u)) = D^{G'_x}(diag' y') · D^G(diag u)` near `(1, x)`, `u ∈ T_x`**
(`F` non-archimedean, `x` semisimple).  `diag(μ(y') u) = Φ(diag' y') · diag u`
(`coe_diag_fixMap_mul`), `diag u` commutes with `diag x` and with `Φ(C(W'_x) × C(V'_x))`
(`commute_fixAmb_of_fixedSub_le`), and `𝔤_x = Φ(𝔤'_x) + 𝔠` (`exists_commute_fixAmb_sub`); then
`exists_nhds_weylDisc_algHom_mul` at `a = diag x`.  The non-archimedean hypothesis is essential:
`|det(1 − Ad)|` on the complement is locally constant only for ultrametric `F`.  Ingredient for
`D^{G_x}(y) = D^{G'_x}(y')·D^{G''_x}(y'')` and `η_{x,G}`, Thesis (6.5.12)–(6.5.13); BP (11.2.11). -/
theorem exists_nhds_weylDisc_fixMap_mul [IsUltrametricDist F]
    (hss : IsSS F (((x : (CliffordAlgebra d.QW)ˣ)) : CliffordAlgebra d.QW)) :
    ∃ U' ∈ 𝓝 (1 : ↥(GSpin (d.restrictFix x hx).QW)), ∃ U ∈ 𝓝 x,
      ∀ y' ∈ U', ∀ u ∈ U, u ∈ d.torusOf x →
        weylDisc d.lie ((d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg y' * u) :
            ↥d.G) : d.ambientˣ) =
          weylDisc (d.restrictFix x hx).lie (((d.restrictFix x hx).diag y' :
              ↥(d.restrictFix x hx).G) : (d.restrictFix x hx).ambientˣ) *
            weylDisc d.lie ((d.diag u : ↥d.G) : d.ambientˣ) := by
  obtain ⟨U, hU, hUprop⟩ := exists_nhds_weylDisc_algHom_mul Φ (d.fixAmb_injective hx)
    (d.restrictFix x hx).lie d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (isSS_diag_of_isSS d hss)
    (fun X hX => d.conj_mem_lie (d.diag x) hX)
    (d.commute_fixAmb_of_fixedSub_le hx le_rfl)
    (fun Y hY => ⟨map_mem_gspin_of_isNondeg _ (d.restrictFix x hx).nondeg hY.1,
      map_mem_gspin_of_isNondeg _ (d.restrictFix x hx).nondeg_QV hY.2⟩)
    (fun X hX hc => d.exists_commute_fixAmb_sub hx hX hc)
  let f : ↥(GSpin (d.restrictFix x hx).QW) × ↥(GSpin d.QW) → d.ambientˣ := fun p =>
    ((d.diag (GSpin.map (d.fixIsoW x) (d.restrictFix x hx).nondeg p.1 * p.2) : ↥d.G) :
      d.ambientˣ)
  have hf : Continuous f := continuous_subtypeVal.comp ((continuous_diag d).comp
    (((GSpin.continuous_map _ _).comp _root_.continuous_fst).mul _root_.continuous_snd))
  have hf1 : f (1, x) = ((d.diag x : ↥d.G) : d.ambientˣ) := by simp [f]
  have h1 : f ⁻¹' U ∈ 𝓝 ((1 : ↥(GSpin (d.restrictFix x hx).QW)), x) :=
    hf.continuousAt.preimage_mem_nhds (hf1 ▸ hU)
  obtain ⟨U₁, hU₁, U₂, hU₂, hprod⟩ := mem_nhds_prod_iff.mp h1
  have h2 : (fun u : ↥(GSpin d.QW) => ((d.diag u : ↥d.G) : d.ambientˣ)) ⁻¹' U ∈ 𝓝 x :=
    (continuous_subtypeVal.comp (continuous_diag d)).continuousAt.preimage_mem_nhds hU
  refine ⟨U₁, hU₁, U₂ ∩ _, inter_mem hU₂ h2, fun y' hy' u hu hux => ?_⟩
  have hmem : f (y', u) ∈ U := hprod (Set.mk_mem_prod hy' hu.1)
  rw [show f (y', u) = _ from d.coe_diag_fixMap_mul hx y' u] at hmem
  have hfix : fixedSub x ≤ fixedSub u := fun w hw => by
    have := hux.2 w hw
    simpa [fixedSub, sub_eq_zero] using this
  have hux' : u * x = x * u := Subgroup.mem_centralizer_singleton_iff.mp hux.1
  rw [coe_diag_fixMap_mul]
  refine hUprop _ _ hmem hu.2 (fun Y hY => (d.restrictFix x hx).conj_mem_lie _ hY)
    (fun X hX => d.conj_mem_lie _ hX) ?_ ?_ (d.commute_fixAmb_of_fixedSub_le hx hfix)
  · rw [← coe_diag_fixMap_mul]
    exact fun X hX => d.conj_mem_lie _ hX
  · have := congrArg (fun g => (((d.diag g : ↥d.G) : d.ambientˣ) : d.ambient)) hux'
    simp only [map_mul, Subgroup.coe_mul, Units.val_mul] at this
    exact this

end GGPData

end GSpinGGP
