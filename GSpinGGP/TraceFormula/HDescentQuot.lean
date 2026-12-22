/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HDescent
import GSpinGGP.TraceFormula.Basic

/-!
# `H̄_x̄(F)` in `H̄(F) = H(F)/A_{G,H}(F)`: closedness, index, quotient measure

For `x ∈ GSpin(W)(F)` let `x̄` be the image of `diag x` in `H̄(F) = H(F)/A_{G,H}(F)`
(`xbar`) and `H̄_x̄(F)` the image of `H_x(F) = Z_H(diag x)(F)` (`HxbSub`).  These are the
group and the subgroup of the semisimple descent formula of Beuzart-Plessis, Astérisque 418,
(3.2.5) (p. 63), at the (non-reductive, p. 66 Remark) group `H/A_{G,H}`; `A_{G,H}` is a split
central torus, so `H̄(F)` and the image of `H_x(F)` are the `F`-points of `H/A_{G,H}` and of the
image of `H_x` (Hilbert 90), and, `H_x` being connected (`HxSub`), the image of `H_x` is the
neutral component `H̄_x̄` of `Z_{H̄}(x̄)`.

* `comap_mk_HxbSub`, `comap_mk_centralizer_xbar`: the preimages in `H(F)` of `H̄_x̄(F)` and of
  `Z_{H̄}(x̄)(F)` are `H_x(F)` and `Z̃_G(diag x) ∩ H(F)` (`A_{G,H}(F) ⊆ H_x(F)`,
  `A_G ∩ H = A_{G,H}`);
* `index_HxbSub`: `[Z_{H̄}(x̄)(F) : H̄_x̄(F)] = |C_x|` (from `index_centralizer_inf_H`), and
  `finiteIndex_HxbSub`;
* `isClosed_HxbSub`: `H̄_x̄(F)` is closed in `H̄(F)`; hence locally compact;
* `exists_isWeilMeasure_HxbSub`: for a right-invariant Haar measure on `H̄_x̄(F)` there is a
  quotient measure on `H̄_x̄(F)\H̄(F)` (`weil_quotient_radon`; `H̄(F)` is unimodular,
  `isMulRightInvariant_haar_HmodAGH`).

The right invariance of the Haar measure of `H̄_x̄(F)` (unimodularity of `H̄_x̄(F)`) is a
hypothesis of `exists_isWeilMeasure_HxbSub`; for every semisimple `x`, it is proved in
`TraceFormula/HDescentUnimod.lean` (`isMulRightInvariant_haar_HxbSub`,
`exists_isWeilMeasure_HxbSub_haar`) from the cited unimodularity of `T_x(F)`
(`renard_isMulRightInvariant_haar_torusOf`).
-/

noncomputable section

open MeasureTheory Topology Filter Set

namespace GSpinGGP

namespace GGPData

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

section Defs

variable (d : GGPData F)

/-- `x̄`: the image of `diag x` in `H(F)/A_{G,H}(F)`. -/
abbrev xbar (x : ↥(GSpin d.QW)) : d.HmodAGH := QuotientGroup.mk (d.diagH x)

/-- `H̄_x̄(F)`: the image of `H_x(F) = Z_H(diag x)(F)` in `H(F)/A_{G,H}(F)`.  For `x`
semisimple, `Z_H(diag x)` is connected (`HxSub`), so its image is connected and of finite index
in `Z_{H̄}(x̄)` (cf. `index_HxbSub`), hence is the neutral component `H̄_x̄ = Z_{H̄}(x̄)^0`; by
Hilbert 90 (`A_{G,H}` is a split torus) `H̄_x̄(F)` is the image of `H_x(F)`. -/
abbrev HxbSub (x : ↥(GSpin d.QW)) : Subgroup d.HmodAGH :=
  (d.HxSub x).map (QuotientGroup.mk' d.AGHinH)

end Defs

variable {d : GGPData F} {x : ↥(GSpin d.QW)}

/-- `A_{G,H}(F) ⊆ H_x(F)`: the scalars are central. -/
theorem AGHinH_le_HxSub : d.AGHinH ≤ d.HxSub x := by
  intro a ha
  rw [mem_HxSub_iff]
  exact (Subgroup.mem_center_iff.mp (d.AGH_le_center (Subgroup.mem_subgroupOf.mp ha))
    (d.diag x)).symm

/-- The preimage of `H̄_x̄(F)` in `H(F)` is `H_x(F)`. -/
theorem comap_mk_HxbSub : (d.HxbSub x).comap (QuotientGroup.mk' d.AGHinH) = d.HxSub x := by
  refine Subgroup.comap_map_eq_self ?_
  rw [QuotientGroup.ker_mk']
  exact AGHinH_le_HxSub

/-- The preimage of `Z_{H̄}(x̄)(F)` in `H(F)` is `Z̃_G(diag x) ∩ H(F)`. -/
theorem comap_mk_centralizer_xbar :
    (Subgroup.centralizer {d.xbar x}).comap (QuotientGroup.mk' d.AGHinH) =
      (d.centralizerModAG (d.diag x) ⊓ d.H).subgroupOf d.H := by
  ext h
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff, QuotientGroup.mk'_apply,
    commute_iff_eq, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.mem_inf, mem_centralizerModAG_iff]
  set g : ↥d.G := (h : ↥d.G)
  set s : ↥d.G := d.diag x
  have hu : (((h * d.diagH x)⁻¹ * (d.diagH x * h) : ↥d.H) : ↥d.G) = s⁻¹ * g⁻¹ * s * g := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, diagH, g, s]; group
  have hcen : ∀ {c : ↥d.G}, c ∈ d.AGH → ∀ k : ↥d.G, k * c = c * k :=
    fun hc k => Subgroup.mem_center_iff.mp (d.AGH_le_center hc) k
  rw [hu]
  constructor
  · intro hm
    -- `a = g s g⁻¹ s⁻¹ = (s⁻¹ g⁻¹ s g)⁻¹`
    have ha : g * s * g⁻¹ * s⁻¹ = (s⁻¹ * g⁻¹ * s * g)⁻¹ := by
      have e := hcen (d.AGH.inv_mem hm) (s * g)
      calc g * s * g⁻¹ * s⁻¹ = (s * g) * (s⁻¹ * g⁻¹ * s * g)⁻¹ * (s * g)⁻¹ := by group
        _ = _ := by rw [e, mul_inv_cancel_right]
    refine ⟨⟨g * s * g⁻¹ * s⁻¹, ?_, by group⟩, h.2⟩
    rw [ha]; exact d.AGH_le_AG (d.AGH.inv_mem hm)
  · rintro ⟨⟨a, ha, e⟩, -⟩
    have haH : a ∈ d.H := by
      have : a = g * s * g⁻¹ * s⁻¹ := by rw [e]; group
      rw [this]
      exact d.H.mul_mem (d.H.mul_mem (d.H.mul_mem h.2 (d.diag_mem_H x)) (d.H.inv_mem h.2))
        (d.H.inv_mem (d.diag_mem_H x))
    have haAGH : a ∈ d.AGH := by rw [← d.AG_inf_H]; exact ⟨ha, haH⟩
    have e2 : s⁻¹ * g⁻¹ * s * g = (s * g)⁻¹ * a⁻¹ * (s * g) := by
      have : a⁻¹ = s * g * s⁻¹ * g⁻¹ := by
        have : a = g * s * g⁻¹ * s⁻¹ := by rw [e]; group
        rw [this]; group
      rw [this]; group
    rw [e2, mul_assoc, ← hcen (d.AGH.inv_mem haAGH), ← mul_assoc, inv_mul_cancel, one_mul]
    exact d.AGH.inv_mem haAGH

/-- **`[Z_{H̄}(x̄)(F) : H̄_x̄(F)] = |C_x|`** (the index of Beuzart-Plessis's (3.2.5),
Astérisque 418, p. 63, at `H/A_{G,H}` and `x̄`): the preimages in `H(F)` are `H_x(F)` and
`Z̃_G(diag x) ∩ H(F)`, of index `|C_x|` (`index_centralizer_inf_H`).  Here `H̄_x̄(F)` is the
image of the full centralizer `Z_H(diag x)(F)`; for `x` semisimple this is BP's
`G_x = Z_G(x)^0` at `H̄` (p. 13), since `Z_H(diag x)` is connected (`HxSub`), and the left side is
BP's index `[Z_{H̄}(x̄)(F) : H̄_x̄(F)]`. -/
theorem index_HxbSub :
    ((d.HxbSub x).subgroupOf (Subgroup.centralizer {d.xbar x})).index =
      Nat.card (d.pmQuot x) := by
  have hsurj := QuotientGroup.mk'_surjective d.AGHinH
  change (d.HxbSub x).relIndex _ = _
  rw [← Subgroup.map_comap_eq_self_of_surjective hsurj (Subgroup.centralizer {d.xbar x}),
    ← Subgroup.relIndex_comap, comap_mk_HxbSub, comap_mk_centralizer_xbar, HxSub_eq_subgroupOf,
    Subgroup.relIndex_subgroupOf inf_le_right]
  exact index_centralizer_inf_H x

/-- `H̄_x̄(F)` has finite index in `Z_{H̄}(x̄)(F)`. -/
theorem finiteIndex_HxbSub :
    ((d.HxbSub x).subgroupOf (Subgroup.centralizer {d.xbar x})).FiniteIndex :=
  ⟨by rw [index_HxbSub]; exact Nat.card_pos.ne'⟩

/-- **`H̄_x̄(F)` is closed in `H̄(F)`**: its preimage `H_x(F)` (a centralizer) is closed. -/
theorem isClosed_HxbSub : IsClosed (d.HxbSub x : Set d.HmodAGH) := by
  rw [← (QuotientGroup.isQuotientMap_mk (N := d.AGHinH)).isClosed_preimage]
  have : (QuotientGroup.mk : ↥d.H → d.HmodAGH) ⁻¹' (d.HxbSub x : Set d.HmodAGH) =
      (d.HxSub x : Set ↥d.H) := by
    rw [← comap_mk_HxbSub]; rfl
  rw [this]
  exact Set.isClosed_centralizer {d.diagH x}

instance locallyCompactSpace_HxbSub : LocallyCompactSpace ↥(d.HxbSub x) :=
  isClosed_HxbSub.isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- **The quotient measure on `H̄_x̄(F)\H̄(F)`** for the Haar measure of `H̄(F)` (unimodular,
`isMulRightInvariant_haar_HmodAGH`) and a right-invariant Haar measure `μx` on `H̄_x̄(F)`
(`weil_quotient_radon`). -/
theorem exists_isWeilMeasure_HxbSub (μx : Measure ↥(d.HxbSub x)) [μx.IsHaarMeasure]
    [μx.IsMulRightInvariant] :
    ∃ m : Measure (CosetSpace (d.HxbSub x).subtype),
      IsWeilMeasure (d.HxbSub x).subtype (Measure.haar : Measure d.HmodAGH) μx m := by
  have := d.isMulRightInvariant_haar_HmodAGH
  obtain ⟨m, hm, -⟩ := weil_quotient_radon (d.HxbSub x).subtype continuous_subtypeVal
    isClosed_HxbSub.isClosedEmbedding_subtypeVal Measure.haar μx
  exact ⟨m, hm⟩

end GGPData

end GSpinGGP
