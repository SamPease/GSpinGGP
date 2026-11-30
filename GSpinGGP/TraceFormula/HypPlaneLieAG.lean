/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HypPlaneSliceIso
import GSpinGGP.TraceFormula.HypPlaneSoW
import GSpinGGP.TraceFormula.GermExp

/-!
# `𝔤 = Lie(A_G) ⊕ (0 ⊕ so_Cliff(V))` when `W` is a hyperbolic plane

When `W` is a hyperbolic plane, `Lie(A_G) = gspin(W) ⊕ F·(0, 1)` (`lieCenterW`) and
`𝔤 = Lie(A_G) ⊕ 𝔰` with `𝔰 = lieSliceV` the slice `0 ⊕ so_Cliff(V)`
(`lie_toSubmodule_eq_lieCenterW_sup`, `disjoint_lieCenterW_lieSliceV`).  The summand `Lie(A_G)`
commutes with `𝔤` (`commute_of_mem_lieCenterW`; not with `C(W) × C(V)`), consists of semisimple
elements (`isSS_of_mem_lieCenterW`) and is orthogonal to the slice for the trace form
(`bilin_lieCenterW_lieSliceV`), and every nilpotent element of `𝔤` lies in the slice
(`mem_lieSliceV_of_isNilpotent`).  These are the hypotheses of the `_in` lemmas of
`TraceFormula/JHatCentral.lean` for `𝔥 = 𝔤`, `𝔷 = Lie(A_G)`, `𝔪 = 𝔰`.  Also `χ = 1` on
`e^Z ∈ A_G(F)` for `Z` near `0` (`eventually_centralChar_expA`, no hypothesis on `W`).
-/

noncomputable section

open MeasureTheory Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-- **`χ = 1` on `e^Z ∈ A_G(F)` for `Z` near `0`**: `ker χ` is open in `A_G(F)`, whose topology is
induced from `(C(W) × C(V))^×`, and `a = e^Z`, `a⁻¹ = e^{−Z}` are near `1` together. -/
theorem eventually_centralChar_expA (χ : CentralCharOn d) :
    ∀ᶠ Z in 𝓝 (0 : d.ambient), ∀ a : ↥d.AG,
      (((a : ↥d.G) : d.ambientˣ) : d.ambient) = expA F Z → χ.toHom a = 1 := by
  let _ := isTopologicalRing_of_moduleTopology F d.ambient
  have hind : Topology.IsInducing (fun a : ↥d.AG => ((a : ↥d.G) : d.ambientˣ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  obtain ⟨V, hVo, hV⟩ := hind.isOpen_iff.mp χ.isOpen_ker
  have h1V : (1 : d.ambientˣ) ∈ V := by
    have : (1 : ↥d.AG) ∈ (fun a : ↥d.AG => ((a : ↥d.G) : d.ambientˣ)) ⁻¹' V := by
      rw [hV]; exact χ.toHom.ker.one_mem
    simpa using this
  have hVn : V ∈ 𝓝 (1 : d.ambientˣ) := hVo.mem_nhds h1V
  rw [Units.isEmbedding_embedProduct.isInducing.nhds_eq_comap] at hVn
  obtain ⟨T, hT, hTV⟩ := Filter.mem_comap.mp hVn
  have hc : Tendsto (fun Z : d.ambient => (expA F Z, MulOpposite.op (expA F (-Z))))
      (𝓝 0) (𝓝 (Units.embedProduct d.ambient 1)) := by
    have he := continuousAt_expA_at_zero F (A := d.ambient)
    have hzn : Tendsto (fun Z : d.ambient => -Z) (𝓝 0) (𝓝 0) := by
      have := (continuous_neg (G := d.ambient)).tendsto 0
      rwa [neg_zero] at this
    have h1 := he.tendsto
    have h2 := he.tendsto.comp hzn
    rw [expA_zero_eq_one] at h1 h2
    simp only [Units.embedProduct_apply, Units.val_one, inv_one, MulOpposite.op_one]
    exact h1.prodMk_nhds (MulOpposite.continuous_op.tendsto 1 |>.comp h2)
  obtain ⟨U, hU, hinv⟩ := expA_mul_expA_neg F (A := d.ambient)
  filter_upwards [hc hT, hU] with Z hZT hZU a ha
  have hai : (((a : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) = expA F (-Z) := by
    have h := hinv _ hZU
    rw [← ha] at h
    exact Units.inv_eq_of_mul_eq_one_right h
  have hmem : ((a : ↥d.G) : d.ambientˣ) ∈ V := by
    apply hTV
    simp only [Set.mem_preimage, Units.embedProduct_apply]
    rw [ha, hai]
    exact hZT
  have : a ∈ (fun a : ↥d.AG => ((a : ↥d.G) : d.ambientˣ)) ⁻¹' V := hmem
  rw [hV] at this
  exact this

/-- **`Lie(A_G) = gspin(W) ⊕ F·(0, 1)`** (for `W` a hyperbolic plane): the pairs `(w, t·1)`,
`w ∈ gspin(W)`. -/
def lieCenterW : Submodule F d.ambient :=
  (gspin d.QW).toSubmodule.prod (Submodule.span F {(1 : CliffordAlgebra d.QV)})

theorem mem_lieCenterW {Z : d.ambient} :
    Z ∈ d.lieCenterW ↔ Z.1 ∈ gspin d.QW ∧ ∃ t : F, Z.2 = algebraMap F _ t := by
  rw [lieCenterW, Submodule.mem_prod, Submodule.mem_span_singleton]
  refine and_congr Iff.rfl ⟨fun ⟨t, ht⟩ => ⟨t, ?_⟩, fun ⟨t, ht⟩ => ⟨t, ?_⟩⟩
  · rw [← ht, Algebra.algebraMap_eq_smul_one]
  · rw [ht, Algebra.algebraMap_eq_smul_one]

/-- `𝔤 = Lie(A_G) + 𝔰`. -/
theorem lie_toSubmodule_eq_lieCenterW_sup :
    d.lie.toSubmodule = d.lieCenterW ⊔ d.lieSliceV.toSubmodule := by
  apply le_antisymm
  · intro Y hY
    obtain ⟨h0, he⟩ := d.slice_decomp_of_mem_lie hY
    rw [he]
    refine Submodule.add_mem_sup (d.mem_lieCenterW.2 ⟨hY.1, _, rfl⟩) ⟨h0, rfl⟩
  · refine sup_le (fun Z hZ => ?_) (fun Y hY => d.lie0_le_lie hY.1)
    obtain ⟨h1, t, ht⟩ := d.mem_lieCenterW.1 hZ
    refine ⟨h1, ?_⟩
    rw [ht, Algebra.algebraMap_eq_smul_one]
    exact (gspin d.QV).smul_mem t (one_mem_gspin d.QV)

/-- `Lie(A_G) ∩ 𝔰 = 0`. -/
theorem disjoint_lieCenterW_lieSliceV : Disjoint d.lieCenterW d.lieSliceV.toSubmodule := by
  rw [Submodule.disjoint_def]
  intro Z hZ hZs
  obtain ⟨-, t, ht⟩ := d.mem_lieCenterW.1 hZ
  have hZ1 : Z.1 = 0 := hZs.2
  have hc : d.cenAlg (0, t) = Z := Prod.ext
    (by rw [hZ1]; show algebraMap F (CliffordAlgebra d.QW) (0 : F) = 0; exact map_zero _) ht.symm
  rw [← hc]
  exact d.cenAlg_eq_zero_of_mem_lie0 (hc ▸ hZs.1)

/-- `Lie(A_G)` commutes with `𝔤` (`W` a hyperbolic plane; `gspin(W)` is commutative). -/
theorem commute_of_mem_lieCenterW (hW : IsHypPlane d.QW) {Z : d.ambient} (hZ : Z ∈ d.lieCenterW)
    {Y : d.ambient} (hY : Y ∈ d.lie) : Commute Z Y := by
  obtain ⟨h1, t, ht⟩ := d.mem_lieCenterW.1 hZ
  have hZe : Z = ((Z.1, algebraMap F _ t) : d.ambient) := Prod.ext rfl ht
  have hev : Z.1 ∈ CliffordAlgebra.evenOdd d.QW 0 :=
    d.fst_mem_evenOdd_of_mem_lie (Y := (Z.1, 0)) ⟨h1, zero_mem _⟩
  rw [hZe]
  exact d.commute_pair_algebraMap_of_hypW hW hev t hY

/-- The elements of `Lie(A_G)` are semisimple (`W` a hyperbolic plane: `ad_W w ∈ so(W)` is
diagonalizable, `isSS_of_mem_soW`). -/
theorem isSS_of_mem_lieCenterW (hW : IsHypPlane d.QW) {Z : d.ambient} (hZ : Z ∈ d.lieCenterW) :
    IsSS F Z := by
  obtain ⟨h1, t, ht⟩ := d.mem_lieCenterW.1 hZ
  refine isSS_prod ?_ ?_
  · have hs := LuoDatum.isSS_of_mem_soW (L := d.luoOf) hW (Y := d.luoOf.fstA (d.toSOLin Z))
      (adV_mem_skewAdjoint h1)
    have hs' : IsSS F (d.luoOf.fstA (d.toSOLin Z)) := hs
    exact isSS_of_isSemisimple_adV d.nondeg h1 (isSemisimple_of_isSS_end hs')
  · rw [ht]; exact isSS_algebraMap t

/-- `Lie(A_G) ⊥ 𝔰` for the trace form. -/
theorem bilin_lieCenterW_lieSliceV {Z Y : d.ambient} (hZ : Z ∈ d.lieCenterW)
    (hY : Y ∈ d.lieSliceV) : d.bilin Z Y = 0 := by
  obtain ⟨-, t, ht⟩ := d.mem_lieCenterW.1 hZ
  have hc1 : (d.cenAlg (0, t)).1 = 0 := by
    show algebraMap F (CliffordAlgebra d.QW) (0 : F) = 0; exact map_zero _
  have hc2 : (d.cenAlg (0, t)).2 = algebraMap F _ t := rfl
  have hZe : Z = ((Z.1, 0) : d.ambient) + d.cenAlg (0, t) :=
    Prod.ext (by rw [Prod.fst_add, hc1, add_zero]) (by rw [Prod.snd_add, hc2, ht, zero_add])
  have h1 : d.bilin ((Z.1, 0) : d.ambient) Y = 0 := by
    rw [bilin_apply]
    have : ((Z.1, 0) : d.ambient) * Y = 0 := Prod.ext (by simp [hY.2]) (by simp)
    rw [this, LinearMap.mulLeft_zero_eq_zero, map_zero]
  rw [hZe, map_add, LinearMap.add_apply, h1, zero_add, bilin_apply,
    (d.cenAlg_commute (0, t) Y).eq, ← bilin_apply]
  exact d.bilin_lie0_lieCenter hY.1 (d.cenAlg_mem_lieCenter _)

/-- Every nilpotent element of `𝔤` lies in the slice (`W` a hyperbolic plane: `so(W)` has no
nonzero nilpotent element, `eq_zero_of_mem_soW_of_isNilpotent`). -/
theorem mem_lieSliceV_of_isNilpotent (hW : IsHypPlane d.QW) {N : d.ambient} (hN : N ∈ d.lie)
    (hn : IsNilpotent N) : N ∈ d.lieSliceV := by
  have h0 := d.mem_lie0_of_isNilpotent hN hn
  refine ⟨h0, ?_⟩
  have hn1 : IsNilpotent (d.luoOf.fstA (d.toSOLin N)) :=
    ((d.isNilpotent_toSOLin_iff h0).2 hn).map d.luoOf.fstA
  obtain ⟨f, f', hf, hf', hp⟩ := LuoDatum.exists_hypPair_W (L := d.luoOf) hW
  have hz := LuoDatum.eq_zero_of_mem_soW_of_isNilpotent (L := d.luoOf) hW hf hf' hp
    (Y := d.luoOf.fstA (d.toSOLin N)) (adV_mem_skewAdjoint h0.1.1) hn1
  have hmem : ((N.1, 0) : d.ambient) ∈ d.lieZero := ⟨h0.1, (soSub d.QV).zero_mem⟩
  have := d.eq_of_toSOLin_eq hmem (zero_mem _) (Prod.ext (by
    show adV d.QW N.1 = adV d.QW 0
    rw [map_zero]; exact hz) (by
    show adV d.QV 0 = adV d.QV 0
    rfl))
  exact congrArg Prod.fst this

end GGPData

end GSpinGGP
