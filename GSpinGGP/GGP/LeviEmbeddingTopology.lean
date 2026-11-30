/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviSubgroup
import GSpinGGP.GGP.LeviStructure

/-!
# A Levi embedding is a closed embedding

* `GSpin.isClosedEmbedding_map`: `GSpin.map` along an isometric embedding of a nondegenerate space
  is a closed embedding.
* `GSpin.map_mem_flagLevi`: its image lies in the Levi subgroup of a flag splitting whose
  weight-zero space is the image of the embedding.
* `GGPData.IsLeviEmbedding.isClosedEmbedding` (hence `.injective`, `.isProperMap`): a Levi
  embedding `ι : G̃(F) → M = P/U` is a closed embedding, through a Levi subgroup `M' ≅ P/U`
  (homeomorphically, by the open mapping theorem) containing the image of `G̃(F)`.
-/

open Module Topology CliffordAlgebra

namespace GSpinGGP

universe u

section MapClosed

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
  [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
  {Q₁ : QuadraticForm F V₁} {Q₂ : QuadraticForm F V₂}

omit [FiniteDimensional F V₁] [FiniteDimensional F V₂] in
/-- An isometry out of a nondegenerate quadratic space is injective. -/
theorem injective_of_isNondeg (f : Q₁ →qᵢ Q₂) (hf : IsNondeg Q₁) : Function.Injective f := by
  intro x y hxy
  rw [← sub_eq_zero]
  apply hf.1
  intro z
  rw [← bform_isometry f, map_sub, hxy, sub_self]; simp

/-- **`GSpin.map` along an isometric embedding is a closed embedding**: it is the restriction of
the injective algebra map `C(V₁) → C(V₂)`, a closed embedding of finite-dimensional spaces, to the
closed subgroups `GSpin`. -/
theorem GSpin.isClosedEmbedding_map (f : Q₁ →qᵢ Q₂) (hf : IsNondeg Q₁) :
    IsClosedEmbedding (GSpin.map f hf) := by
  have : T2Space (CliffordAlgebra Q₁) := t2Space_of_moduleTopology F _
  have : T2Space (CliffordAlgebra Q₂) := t2Space_of_moduleTopology F _
  have : IsTopologicalRing (CliffordAlgebra Q₁) := isTopologicalRing_of_moduleTopology F _
  have : IsTopologicalRing (CliffordAlgebra Q₂) := isTopologicalRing_of_moduleTopology F _
  have hΦ : IsClosedEmbedding (CliffordAlgebra.map f) :=
    LinearMap.isClosedEmbedding_of_injective (f := (CliffordAlgebra.map f).toLinearMap)
      (LinearMap.ker_eq_bot.2 (map_injective_of_injective f (injective_of_isNondeg f hf)))
  have hU : IsClosedEmbedding (Units.map (CliffordAlgebra.map f).toMonoidHom) :=
    hΦ.units_map
  have h1 := (isClosed_GSpin Q₁).isClosedEmbedding_subtypeVal
  have h2 := (isClosed_GSpin Q₂).isClosedEmbedding_subtypeVal
  rw [← h2.of_comp_iff]
  exact hU.comp h1

end MapClosed

section MapLevi

variable {K : Type*} [Field K] [Invertible (2 : K)]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  [Module.Finite K V'] {Q : QuadraticForm K V} {Q' : QuadraticForm K V'}

/-- **`GSpin(W̃)` lies in the Levi subgroup of a splitting with weight-zero space `W̃`**: `P(map h)`
preserves `W̃ = j(V')` and fixes `W̃^⊥`, which contains every basis vector of nonzero weight. -/
theorem GSpin.map_mem_flagLevi (j : Q' →qᵢ Q) (hQ' : IsNondeg Q') {ι : Type*} (b : Basis ι K V)
    (wt : ι → ℤ) (horth : ∀ i k, wt i + wt k ≠ 0 → bform Q (b i) (b k) = 0)
    (h0 : wtSpan b wt 0 = LinearMap.range j.toLinearMap) (h : GSpin Q') :
    GSpin.map j hQ' h ∈ flagLevi (Q := Q) b wt := by
  refine mem_flagLevi_iff.2 fun k => ?_
  rw [isHomog_iff_mem_wtSpan]
  by_cases hk : wt k = 0
  · have hbk : b k ∈ LinearMap.range j.toLinearMap := by
      rw [← h0]; exact Submodule.subset_span ⟨k, hk, rfl⟩
    obtain ⟨x, hx⟩ := hbk
    rw [hk, h0, ← hx]
    change specP Q (GSpin.map j hQ' h) (j x) ∈ _
    rw [specP_map_apply]
    exact ⟨_, rfl⟩
  · have hperp : ∀ v ∈ wtSpan b wt 0, bform Q v (b k) = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        exact horth i k (by rw [show wt i = 0 from hi, zero_add]; exact hk)
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul c x _ hx => simp [hx]
    rw [specP_map_apply_of_orth j hQ' h fun w => by
      rw [polar_eq_two_mul_bform, hperp _ (h0 ▸ ⟨w, rfl⟩), mul_zero]]
    exact Submodule.subset_span ⟨k, rfl, rfl⟩

omit [Module.Finite K V'] in
/-- A flag splitting whose weight-zero space is the image of an isometric embedding `j` of a
nondegenerate space orthogonal to the top of the flag, of complementary dimension
(`exists_flagSplitting_wtSpan_zero`). -/
theorem exists_flagSplitting_wtSpan_zero_range {V : Type u} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [FiniteDimensional K V'] {Q : QuadraticForm K V} (hQ : IsNondeg Q)
    (hQ' : IsNondeg Q') (F : IsotropicFlag Q) (j : Q' →qᵢ Q)
    (horth : ∀ x, ∀ z ∈ F.top, QuadraticMap.polar Q (j x) z = 0)
    (hdim : finrank K V' + 2 * finrank K F.top = finrank K V) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (b : Basis ι K V) (wt : ι → ℤ),
      IsFlagSplitting F b wt ∧ wtSpan b wt 0 = LinearMap.range j.toLinearMap := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero' K
  have hQ'n : ∀ x, (∀ y, bform Q' x y = 0) → x = 0 := fun x hx => hQ'.1 x hx
  have hjinj : Function.Injective j := by
    intro x y hxy
    rw [← sub_eq_zero]
    apply hQ'n
    intro z
    rw [← bform_isometry j, map_sub, hxy, sub_self]; simp
  refine exists_flagSplitting_wtSpan_zero hQ F _ ?_ ?_ ?_
  · rintro _ ⟨x, rfl⟩ z hz
    have := horth x z hz
    rw [polar_eq_two_mul_bform] at this
    exact (mul_eq_zero.1 this).resolve_left h2
  · rintro _ ⟨x, rfl⟩ hx
    have : x = 0 := hQ'n x fun y => by
      rw [← bform_isometry j]; exact hx _ ⟨y, rfl⟩
    simp [this]
  · rw [LinearMap.finrank_range_of_inj hjinj]; exact hdim

end MapLevi

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- **A Levi embedding is a closed embedding** (general form): if `ι(g)` is the class of
`(GSpin.map jW (s g)₁, GSpin.map jV (s g)₂)` for a closed embedding `s` and isometric embeddings
`jW`, `jV` orthogonal to the flag tops of complementary dimensions, then `ι` is a closed embedding.
Proof: the images lie in the Levi subgroup `M` of splittings with weight-zero spaces `im jW`,
`im jV` (`GSpin.map_mem_flagLevi`); `M ≅ P/U` is a homeomorphism (its inverse is induced by the
continuous projection `P → M`, `IsLevi.continuous_proj`), and `GSpin.map` is a closed embedding. -/
theorem isClosedEmbedding_of_levi_pair {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot FW FV}
    {XW XV : Type} [AddCommGroup XW] [Module F XW] [FiniteDimensional F XW]
    [AddCommGroup XV] [Module F XV] [FiniteDimensional F XV]
    {QXW : QuadraticForm F XW} {QXV : QuadraticForm F XV} (hXW : IsNondeg QXW) (hXV : IsNondeg QXV)
    (jW : QXW →qᵢ d.QW) (jV : QXV →qᵢ d.QV)
    (hjW : ∀ x, ∀ z ∈ FW.top, QuadraticMap.polar d.QW (jW x) z = 0)
    (hjV : ∀ y, ∀ z ∈ FV.top, QuadraticMap.polar d.QV (jV y) z = 0)
    (hdW : finrank F XW + 2 * finrank F FW.top = d.m)
    (hdV : finrank F XV + 2 * finrank F FV.top = d.m + 2 * d.r + 1)
    (s : ↥d'.G → GSpin QXW × GSpin QXV) (hs : IsClosedEmbedding s)
    (hg : ∀ g, ∃ p : ↥(d.whittB FW FV),
      (p : ↥d.G) = d.pair (GSpin.map jW hXW (s g).1, GSpin.map jV hXV (s g).2) ∧
      ι g = QuotientGroup.mk p) :
    IsClosedEmbedding ι := by
  obtain ⟨ιW, _, _, bW, wtW, hsW, hW0⟩ := exists_flagSplitting_wtSpan_zero_range d.nondeg hXW FW
    jW hjW (by rw [finrank_fin_fun]; exact hdW)
  obtain ⟨ιV, _, _, bV, wtV, hsV, hV0⟩ := exists_flagSplitting_wtSpan_zero_range d.nondeg_QV hXV
    FV jV hjV (by rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]; omega)
  let L : d.FlagLeviDatum := ⟨FW, FV, ιW, ιV, bW, wtW, bV, wtV, hsW, hsV⟩
  have hL : d.IsLevi FW FV L.M := L.isLevi
  let ψ : ↥d'.G → ↥d.G := fun g => d.pair (GSpin.map jW hXW (s g).1, GSpin.map jV hXV (s g).2)
  have hψ : IsClosedEmbedding ψ :=
    d.pairEquiv.toHomeomorph.isClosedEmbedding.comp
      (((GSpin.isClosedEmbedding_map jW hXW).prodMap (GSpin.isClosedEmbedding_map jV hXV)).comp hs)
  have hmem : ∀ g, ψ g ∈ L.M := fun g =>
    ⟨GSpin.map_mem_flagLevi jW hXW bW wtW hsW.orth hW0 _,
      GSpin.map_mem_flagLevi jV hXV bV wtV hsV.orth hV0 _⟩
  let ψM : ↥d'.G → ↥L.M := fun g => ⟨ψ g, hmem g⟩
  have hψM : IsClosedEmbedding ψM := by
    rw [← hL.isClosed.isClosedEmbedding_subtypeVal.of_comp_iff]
    exact hψ
  -- `M ≅ P/U` as topological spaces
  have hsymm : ∀ p : ↥(d.whittB FW FV),
      hL.leviQuotEquiv.symm (QuotientGroup.mk p) = hL.proj p := by
    intro p
    rw [MulEquiv.symm_apply_eq, IsLevi.leviQuotEquiv_apply, eq_comm, QuotientGroup.eq]
    exact hL.inv_proj_mul_mem p
  let e : ↥L.M ≃ₜ d.LeviQuot FW FV :=
    { toEquiv := hL.leviQuotEquiv.toEquiv
      continuous_toFun := continuous_quotient_mk'.comp
        ((continuous_subtypeVal).subtype_mk fun m : ↥L.M => hL.le m.property)
      continuous_invFun := by
        rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
        convert hL.continuous_proj using 1
        funext p
        exact hsymm p }
  have hι : (ι : ↥d'.G → d.LeviQuot FW FV) = e ∘ ψM := by
    funext g
    obtain ⟨p, hp, hιg⟩ := hg g
    rw [hιg]
    change _ = QuotientGroup.mk _
    congr 1
    exact Subtype.ext hp
  rw [hι]
  exact e.isClosedEmbedding.comp hψM

/-- **A Levi embedding `ι : G̃(F) → M = P/U` is a closed embedding** (both the direct and the
swapped form). -/
theorem IsLeviEmbedding.isClosedEmbedding {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot FW FV} (hι : d.IsLeviEmbedding FW FV d' ι) :
    IsClosedEmbedding ι := by
  have fW : finrank F (Fin d'.m → F) = d'.m := finrank_fin_fun F
  have fV : finrank F d'.V = d'.m + (2 * d'.r + 1) := by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]
  rcases hι with ⟨jW, jV, hjW, hjV, hdW, hdV, hg⟩ | ⟨jW, jV, hjW, hjV, hdW, hdV, hg⟩
  · exact d.isClosedEmbedding_of_levi_pair d'.nondeg d'.nondeg_QV jW jV hjW hjV (by omega)
      (by omega) (fun g => (d'.fst g, d'.snd g)) d'.pairEquiv.symm.toHomeomorph.isClosedEmbedding hg
  · exact d.isClosedEmbedding_of_levi_pair d'.nondeg_QV d'.nondeg jW jV hjW hjV (by omega)
      (by omega) (fun g => (d'.snd g, d'.fst g))
      ((Homeomorph.prodComm _ _).isClosedEmbedding.comp
        d'.pairEquiv.symm.toHomeomorph.isClosedEmbedding) hg

/-- A Levi embedding is injective. -/
theorem IsLeviEmbedding.injective {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot FW FV} (hι : d.IsLeviEmbedding FW FV d' ι) :
    Function.Injective ι :=
  (hι.isClosedEmbedding d).injective

/-- A Levi embedding is a proper map. -/
theorem IsLeviEmbedding.isProperMap {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {d' : GGPData F} {ι : ↥d'.G →* d.LeviQuot FW FV} (hι : d.IsLeviEmbedding FW FV d' ι) :
    IsProperMap ι :=
  (hι.isClosedEmbedding d).isProperMap

end GGPData

end GSpinGGP
