/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GxThetaLink
import GSpinGGP.TraceFormula.HDescentUnimod
import GSpinGGP.TraceFormula.DiagNbhdSignCore
import GSpinGGP.Foundations.WeilMeasureSES

/-!
# Centralizer and quotient-measure comparison in the `G_x` θ-link

For semisimple `x ∈ GSpin(W)(F)` with `W'_x` nondegenerate and a regular read point
`y = centProd (g', s₁, s₂) ∈ G_x(F)` (`g' ∈ G'_{x,reg}(F)`, `s₁, s₂ ∈ txEllRegSet x`),
`G_y(F)` is the image of `(G'_x)_{g'}(F) × (T_x)_{s₁}(F) × (T_x)_{s₂}(F)` under `centProd`
(`exists_centProd_eq_of_mem_centG`), with kernel `kerCentProd ≅ F^× × F^×`.  This file compares
Beuzart-Plessis' canonical measures `d_c t` and the resulting orbital quotient measures across the
central epimorphism `centProdCent : G'_x(F) × (T_x(F) × T_x(F)) → G_x(F)`:

* **Centralizer `d_c`-measures on `T_x`**: for `s ∈ txEllRegSet x` whose centralizer
  `T_s = Z_{T_x}(s)` is abelian, there is a Haar measure `μ_s` on `T_s` whose quotient by
  `d_c a` (`txDcA`) gives the compact space `F^×\T_s` measure `1` (`IsTxCentDcMeasure`,
  `exists_isTxCentDcMeasure`).  Pushing `txQuotMeasure` (`dt / d_c a`) along `T_x/F^× → T_s\T_x`
  yields the Weil measure for `Measure.haar` and `μ_s` (`isWeilMeasure_map_txQuotMeasure`, via
  `isWeilMeasure_map_quotient_of_compact_prob`).
* **Split-centre measure matching (constant `1`)**: for `L = extendFix L'` (`L'.M = M(g')`),
  `fixEmbed` identifies `L'.AGx g' ≃ₜ* L.AGx y` (`agxEquivOfAMF`), giving a splitting
  `agxProdEquivOfAMF : L.AGx y × kerCentProd ≃ₜ* L'.AGx g' × (F^× × F^×)` which preserves the unique
  maximal compact subgroups (`ReducedLeviDatum.le_AGxOne_of_isCompact`, `le_kerUnits_of_isCompact`,
  `le_txUnitScalars_of_isCompact`) and carries `d_c a_y ⊗ d_c k` to `d_c a' ⊗ d_c a₁ ⊗ d_c a₂`
  with constant `1` (`map_agxProdEquivOfAMF_measure`).
* **Centralizer measure comparison (constant `1`)**: on `S = centProdCent⁻¹(G_y) =
  (G'_x)_{g'} × (T_x)_{s₁} × (T_x)_{s₂}`, the product `d_c t' ⊗ μ₁ ⊗ μ₂` is the extension of
  `d_c t_y` (`L.dcMeasure y`) by `d_c k` (`kerDc`) with constant `1`
  (`integral_dcMeasure_centProd_eq`, via `isWeilMeasure_map_of_isSES_central` and
  `ReducedLeviDatum.dcMeasure_eq`).
* **Orbital quotient measure comparison (constant `1`)**: the Weil quotient measure
  `gxOrbQuot (gxFactorMeasure) hGyGx (L.dcMeasure y)` on `G_y\G_x` equals the pushforward of
  `d'.orbQuotMeasure g' (L'.dcMeasure g') ⊗ txQuotMeasure ⊗ txQuotMeasure` under the map
  `centProdOrbMap : G'_{g'}\G'_x × (T_x/F^× × T_x/F^×) → G_y\G_x`
  (`gxOrbQuot_gxFactorMeasure_eq`, via `isWeilMeasure_map_of_isSES_central` and
  `IsWeilMeasure.unique`).  The constant is `1` because `gxFactorMeasure` is by definition
  `dg' ⊗ dt₁ ⊗ dt₂ / d_c k`, with the same `Measure.haar` as in `thetaF` and `txQuotMeasure`; it is
  not Beuzart-Plessis' measure defined through the exponential map.

This file binds `[NontriviallyNormedField F] [PAdicField F]` to match the `extendFix` and
`gxIwasawaKOfFix` sections of `TraceFormula/GxThetaLink.lean` and avoid cross-binder typeclass
overhead.
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped ENNReal NNReal

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. Centralizers in `T_x(F)` and their `d_c`-measures -/

section TxCentMeasure

variable (d : GGPData F) (x : ↥(GSpin d.QW))

/-- The scalars `F^× ⊆ T_x(F)` lie in every centralizer `Z_{T_x}(s)` (`scalarsIn_le_center`). -/
theorem scalarsIn_le_txCent (s : ↥(d.torusOf x)) :
    d.scalarsIn (d.torusOf x) ≤ Subgroup.centralizer ({s} : Set ↥(d.torusOf x)) := fun _ ha =>
  Subgroup.mem_centralizer_singleton_iff.2
    (Subgroup.mem_center_iff.1 (d.scalarsIn_le_center (d.torusOf x) ha) s).symm

/-- `T_x(F)/F^× → Z_{T_x}(s)\T_x(F)`, `[t] ↦ Z_{T_x}(s) t`. -/
def txQuotToCentQuot (s : ↥(d.torusOf x)) :
    d.TorusQuot (d.torusOf x) →
      CosetSpace (Subgroup.centralizer ({s} : Set ↥(d.torusOf x))).subtype :=
  Quotient.lift (CosetSpace.mk (Subgroup.centralizer ({s} : Set ↥(d.torusOf x))).subtype)
    fun a b h => by
      change QuotientGroup.leftRel (d.scalarsIn (d.torusOf x)) a b at h
      rw [QuotientGroup.leftRel_apply] at h
      refine (CosetSpace.mk_eq_mk_iff _ _ _).2 ((CosetSpace.rel_iff _ _ _).2 ?_)
      have hmem : a⁻¹ * b ∈ Subgroup.centralizer ({s} : Set ↥(d.torusOf x)) :=
        d.scalarsIn_le_txCent x s h
      refine ⟨⟨a⁻¹ * b, hmem⟩, ?_⟩
      change b = (a⁻¹ * b) * a
      have hc := Subgroup.mem_center_iff.1 (d.scalarsIn_le_center (d.torusOf x) h) a
      rw [← hc, mul_inv_cancel_left]

@[simp] theorem txQuotToCentQuot_mk (s t : ↥(d.torusOf x)) :
    d.txQuotToCentQuot x s (QuotientGroup.mk t) =
      CosetSpace.mk (Subgroup.centralizer ({s} : Set ↥(d.torusOf x))).subtype t := rfl

theorem continuous_txQuotToCentQuot (s : ↥(d.torusOf x)) :
    Continuous (d.txQuotToCentQuot x s) :=
  (QuotientGroup.isQuotientMap_mk (d.scalarsIn (d.torusOf x))).continuous_iff.2
    (CosetSpace.continuous_mk _)

/-- **`d_c`-measure on the centralizer `Z_{T_x}(s)` of `s ∈ txEllRegSet x`**: a Haar measure `μ` on
`Z_{T_x}(s)` whose quotient by `d_c a` (`txDcA`) gives `F^×\Z_{T_x}(s)` measure `1`. -/
def IsTxCentDcMeasure (s : ↥(d.torusOf x))
    (μ : Measure ↥(Subgroup.centralizer ({s} : Set ↥(d.torusOf x)))) : Prop :=
  μ.IsHaarMeasure ∧
    ∃ m : Measure (CosetSpace (Subgroup.inclusion (d.scalarsIn_le_txCent x s))),
      IsWeilMeasure (Subgroup.inclusion (d.scalarsIn_le_txCent x s)) μ (d.txDcA x) m ∧
        m Set.univ = 1

variable {d x}

/-- At a regular read point `y = centProd (g', s₁, s₂)`, both `Z_{T_x}(s₁)` and `Z_{T_x}(s₂)`
are commutative (`commute_of_mem_centG`, `commute_snd_of_commute_centProd`). -/
theorem commute_of_mem_txCent (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie) :
    (∀ a b : ↥(d.torusOf x), Commute a s₁ → Commute b s₁ → Commute a b) ∧
    (∀ a b : ↥(d.torusOf x), Commute a s₂ → Commute b s₂ → Commute a b) := by
  refine ⟨fun a b ha hb => ?_, fun a b ha hb => ?_⟩
  · have hmem : ∀ t : ↥(d.torusOf x), Commute t s₁ →
        d.centProd hx (1, (t, 1)) ∈ d.centG (d.centProd hx (g', (s₁, s₂))) := fun t ht => by
      have hp : Commute ((1 : ↥(d.restrictFix x hx).G), (t, (1 : ↥(d.torusOf x))))
          (g', (s₁, s₂)) :=
        Prod.ext (Commute.one_left g') (Prod.ext ht.eq (Commute.one_left s₂))
      exact Subgroup.mem_centralizer_singleton_iff.2 (hp.map (d.centProd hx)).eq
    have hc := commute_of_mem_centG hyreg (hmem a ha) (hmem b hb)
    have h2 := d.commute_snd_of_commute_centProd hx (1, (a, 1)) (b, 1) hc
    exact (Prod.ext_iff.1 h2.eq).1
  · have hmem : ∀ t : ↥(d.torusOf x), Commute t s₂ →
        d.centProd hx (1, (1, t)) ∈ d.centG (d.centProd hx (g', (s₁, s₂))) := fun t ht => by
      have hp : Commute ((1 : ↥(d.restrictFix x hx).G), ((1 : ↥(d.torusOf x)), t))
          (g', (s₁, s₂)) :=
        Prod.ext (Commute.one_left g') (Prod.ext (Commute.one_left s₁) ht.eq)
      exact Subgroup.mem_centralizer_singleton_iff.2 (hp.map (d.centProd hx)).eq
    have hc := commute_of_mem_centG hyreg (hmem a ha) (hmem b hb)
    have h2 := d.commute_snd_of_commute_centProd hx (1, (1, a)) (1, b) hc
    exact (Prod.ext_iff.1 h2.eq).2

/-- At a regular read point `y = centProd (g', s₁, s₂)`, `Z_{T_x}(s₁)` is commutative. -/
theorem commute_of_mem_txCent_fst (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    {a b : ↥(d.torusOf x)} (ha : Commute a s₁) (hb : Commute b s₁) : Commute a b :=
  (commute_of_mem_txCent hx hyreg).1 a b ha hb

/-- At a regular read point `y = centProd (g', s₁, s₂)`, `Z_{T_x}(s₂)` is commutative. -/
theorem commute_of_mem_txCent_snd (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    {a b : ↥(d.torusOf x)} (ha : Commute a s₂) (hb : Commute b s₂) : Commute a b :=
  (commute_of_mem_txCent hx hyreg).2 a b ha hb

/-- For `s ∈ txEllRegSet x`, the quotient `F^×\Z_{T_x}(s)` is compact
(`exists_isCompact_of_mem_txEllRegSet`). -/
theorem compactSpace_cosetSpace_scalarsIn_txCent {s : ↥(d.torusOf x)}
    (hs : s ∈ d.txEllRegSet x) :
    CompactSpace (CosetSpace (Subgroup.inclusion (d.scalarsIn_le_txCent x s))) := by
  obtain ⟨C, hC, hcov⟩ := exists_isCompact_of_mem_txEllRegSet hs
  set T := Subgroup.centralizer ({s} : Set ↥(d.torusOf x))
  have hTcl : IsClosed (T : Set ↥(d.torusOf x)) := Set.isClosed_centralizer {s}
  refine CosetSpace.compactSpace_of_forall_eq_mul
    (Subgroup.inclusion (d.scalarsIn_le_txCent x s)) (C := T.subtype ⁻¹' C)
    (hTcl.isClosedEmbedding_subtypeVal.isCompact_preimage hC) fun t => ?_
  have hct : Commute t.val s := Subgroup.mem_centralizer_singleton_iff.1 t.property
  obtain ⟨k, hkC, c, hkc⟩ := hcov t.val hct
  have hk_eq : t.val = d.txScalar x c * k := by
    refine Subtype.ext ?_
    rw [hkc, Subgroup.coe_mul, coe_txScalar]
    exact (scalarGSpin_commute d.QW c (k : ↥(GSpin d.QW))).symm.eq
  have hkT : k ∈ T := by
    have : k = (d.txScalar x c)⁻¹ * t.val := by rw [hk_eq, inv_mul_cancel_left]
    rw [this]
    exact T.mul_mem (T.inv_mem (d.scalarsIn_le_txCent x s (Subgroup.mem_subgroupOf.2 ⟨c, rfl⟩)))
      t.property
  exact ⟨⟨d.txScalar x c, Subgroup.mem_subgroupOf.2 ⟨c, rfl⟩⟩, ⟨k, hkT⟩, hkC, Subtype.ext hk_eq⟩

/-- Any left Haar measure on an abelian centralizer `Z_{T_x}(s)` is right-invariant. -/
private theorem isMulRightInvariant_txCent {s : ↥(d.torusOf x)}
    (hcomm : ∀ a b : ↥(d.torusOf x), Commute a s → Commute b s → Commute a b)
    (μ : Measure ↥(Subgroup.centralizer ({s} : Set ↥(d.torusOf x)))) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant :=
  isMulRightInvariant_of_forall_commute
    (fun a b => Subtype.ext (hcomm a.val b.val
      (Subgroup.mem_centralizer_singleton_iff.1 a.property)
      (Subgroup.mem_centralizer_singleton_iff.1 b.property)).eq) μ

/-- `txDcA x` is right-invariant on the central subgroup `scalarsIn (torusOf x)`. -/
private theorem isMulRightInvariant_txDcA (d : GGPData F) (x : ↥(GSpin d.QW)) :
    (d.txDcA x).IsMulRightInvariant :=
  isMulRightInvariant_of_forall_commute
    (fun a b => Subtype.ext
      (Subgroup.mem_center_iff.1 (d.scalarsIn_le_center (d.torusOf x) a.property) b.val).symm) _

/-- Local-compactness of closed centralizers `Z_{T_x}(s)`. -/
private theorem locallyCompactSpace_txCent (d : GGPData F) (x : ↥(GSpin d.QW))
    (s : ↥(d.torusOf x)) :
    LocallyCompactSpace ↥(Subgroup.centralizer ({s} : Set ↥(d.torusOf x))) :=
  (Set.isClosed_centralizer {s}).locallyCompactSpace

/-- Existence of the `d_c`-measure on an abelian centralizer `Z_{T_x}(s)` for
`s ∈ txEllRegSet x`. -/
theorem exists_isTxCentDcMeasure {s : ↥(d.torusOf x)} (hs : s ∈ d.txEllRegSet x)
    (hcomm : ∀ a b : ↥(d.torusOf x), Commute a s → Commute b s → Commute a b) :
    ∃ μ, d.IsTxCentDcMeasure x s μ := by
  set T := Subgroup.centralizer ({s} : Set ↥(d.torusOf x))
  set ι := Subgroup.inclusion (d.scalarsIn_le_txCent x s)
  have hTcl : IsClosed (T : Set ↥(d.torusOf x)) := Set.isClosed_centralizer {s}
  have := locallyCompactSpace_txCent d x s
  have hemb : IsClosedEmbedding ι :=
    (IsClosedEmbedding.of_comp_iff hTcl.isClosedEmbedding_subtypeVal).1
      (d.isClosed_scalarsIn_torusOf x).isClosedEmbedding_subtypeVal
  have : IsClosed (ι.range : Set ↥T) := by rw [MonoidHom.coe_range]; exact hemb.isClosed_range
  have : CompactSpace (CosetSpace ι) := compactSpace_cosetSpace_scalarsIn_txCent hs
  have := isMulRightInvariant_txDcA d x
  set ν0 : Measure ↥T := Measure.haar
  have := isMulRightInvariant_txCent hcomm ν0
  obtain ⟨m0, hW0, -⟩ :=
    weil_quotient ι (continuous_inclusion (d.scalarsIn_le_txCent x s)) hemb ν0 (d.txDcA x)
  have : IsFiniteMeasureOnCompacts m0 :=
    hW0.isFiniteMeasureOnCompacts (continuous_inclusion (d.scalarsIn_le_txCent x s)) hemb
  have hfin : m0 Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  have hpos : m0 Set.univ ≠ 0 := fun h0 => hW0.ne_zero (Measure.measure_univ_eq_zero.1 h0)
  refine ⟨(m0 Set.univ)⁻¹ • ν0,
    Measure.IsHaarMeasure.smul ν0 (ENNReal.inv_ne_zero.2 hfin) (ENNReal.inv_ne_top.2 hpos),
    (m0 Set.univ)⁻¹ • m0, hW0.smul_left _, ?_⟩
  simp only [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos hfin]

/-- Pushing `txQuotMeasure` (`dt / d_c a`) along `T_x/F^× → Z_{T_x}(s)\T_x` gives the Weil measure
for `Measure.haar` on `T_x` and the `d_c`-measure `μ` on `Z_{T_x}(s)`
(`isWeilMeasure_map_quotient_of_compact_prob`). -/
theorem isWeilMeasure_map_txQuotMeasure {s : ↥(d.torusOf x)}
    (hcomm : ∀ a b : ↥(d.torusOf x), Commute a s → Commute b s → Commute a b)
    {μ : Measure ↥(Subgroup.centralizer ({s} : Set ↥(d.torusOf x)))}
    (hμ : d.IsTxCentDcMeasure x s μ) :
    IsWeilMeasure (Subgroup.centralizer ({s} : Set ↥(d.torusOf x))).subtype Measure.haar μ
      ((d.txQuotMeasure x).map (d.txQuotToCentQuot x s)) := by
  obtain ⟨hμH, m, hmW, hm1⟩ := hμ
  have := isMulRightInvariant_txCent hcomm μ
  obtain ⟨μA, hμA, hW⟩ := d.isTxDcQuotient_txQuotMeasure x
  obtain rfl : μA = d.txDcA x := IsTxDcMeasure.unique hμA (d.isTxDcMeasure_txDcA x)
  exact isWeilMeasure_map_quotient_of_compact_prob (d.scalarsIn_le_txCent x s)
    (d.isClosed_scalarsIn_torusOf x) (Set.isClosed_centralizer {s})
    (d.scalarsIn_le_center (d.torusOf x)) hW hmW hm1 (d.txQuotToCentQuot x s)
    (d.txQuotToCentQuot_mk x s)

end TxCentMeasure

/-! ## 2. Maximal compact subgroup of `L.AGx` and the split-centre splitting -/

section SplitCentre

/-- **`A_{G_y}(F)^1` contains every compact subgroup of `A_{G_y}(F)`**: on a compact subgroup every
coordinate character `L.char c` has norm `1` (`norm_char_eq_one_of_zpow_mem_compact`), so
`L.HM = 0`. -/
theorem ReducedLeviDatum.le_AGxOne_of_isCompact {d : GGPData F} (L : d.ReducedLeviDatum)
    (y : ↥d.G) (K : Subgroup ↥(L.AGx y)) (hK : IsCompact (K : Set ↥(L.AGx y))) :
    K ≤ L.AGxOne y := fun a ha => by
  rw [L.mem_AGxOne]
  funext c
  have htoM : Continuous (L.AGxToM y) :=
    Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _
  have hcont : Continuous fun u : ↥(L.AGx y) => ((L.char c (L.AGxToM y u) : Fˣ) : F) :=
    (L.continuous_char c).comp htoM
  have h1 := norm_char_eq_one_of_zpow_mem_compact ((L.char c).comp (L.AGxToM y)) hcont hK
    fun n => K.zpow_mem ha n
  exact Real.log_eq_zero.2 (Or.inr (Or.inl h1))

/-- Central scalar pairs `(c₁, c₂)` lie in `L.AMF` (`scalarW_mem_AMF`, `scalarV_mem_AMF`). -/
theorem ReducedLeviDatum.scalarPair_mem_AMF {d : GGPData F} (L : d.ReducedLeviDatum)
    (c₁ c₂ : Fˣ) : d.scalarPair c₁ c₂ ∈ L.AMF := by
  have heq : d.scalarPair c₁ c₂ =
      ((L.scalarW c₁ : ↥L.M) : ↥d.G) * ((L.scalarV c₂ : ↥L.M) : ↥d.G) := by
    refine d.G_ext ?_ ?_
    · rw [map_mul, scalarPair, fst_pair]
      change scalarGSpin d.QW c₁ = d.fst (d.pair (scalarGSpin d.QW c₁, 1)) *
        d.fst (d.pair (1, scalarGSpin d.QV c₂))
      rw [fst_pair, fst_pair, mul_one]
    · rw [map_mul, scalarPair, snd_pair]
      change scalarGSpin d.QV c₂ = d.snd (d.pair (scalarGSpin d.QW c₁, 1)) *
        d.snd (d.pair (1, scalarGSpin d.QV c₂))
      rw [snd_pair, snd_pair, one_mul]
  rw [heq]
  exact L.AMF.mul_mem (L.scalarW_mem_AMF c₁) (L.scalarV_mem_AMF c₂)

variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- **Topological group isomorphism `kerCentProd ≃ₜ* F^× × F^×`** (scalars inside `T_x(F)`),
via projection onto the two `T_x` coordinates and `MonoidHom.isOpenMap_of_sigmaCompact`. -/
def kerScalarsEquiv (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype)) :
    ↥(d.kerCentProd hx) ≃ₜ*
      (↥(d.scalarsIn (d.torusOf x)) × ↥(d.scalarsIn (d.torusOf x))) := by
  have hmem : ∀ k : ↥(d.kerCentProd hx),
      k.val.2.1 ∈ d.scalarsIn (d.torusOf x) ∧ k.val.2.2 ∈ d.scalarsIn (d.torusOf x) := fun k => by
    obtain ⟨c₁, c₂, -, h1, h2⟩ := (d.centProd_eq_one_iff hx k.val.1 k.val.2).1 k.property
    exact ⟨Subgroup.mem_subgroupOf.2 ⟨c₁⁻¹, h1.symm⟩, Subgroup.mem_subgroupOf.2 ⟨c₂⁻¹, h2.symm⟩⟩
  let φ : ↥(d.kerCentProd hx) →*
      (↥(d.scalarsIn (d.torusOf x)) × ↥(d.scalarsIn (d.torusOf x))) :=
    { toFun := fun k => (⟨k.val.2.1, (hmem k).1⟩, ⟨k.val.2.2, (hmem k).2⟩)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hcont : Continuous φ :=
    ((_root_.continuous_fst.comp (_root_.continuous_snd.comp continuous_subtypeVal)).subtype_mk
      _).prodMk
      ((_root_.continuous_snd.comp (_root_.continuous_snd.comp continuous_subtypeVal)).subtype_mk _)
  have hbij : Function.Bijective φ := by
    constructor
    · intro k₁ k₂ h
      obtain ⟨c₁, c₂, e0, e1, e2⟩ := (d.centProd_eq_one_iff hx k₁.val.1 k₁.val.2).1 k₁.property
      obtain ⟨c₁', c₂', e0', e1', e2'⟩ := (d.centProd_eq_one_iff hx k₂.val.1 k₂.val.2).1 k₂.property
      have h1 : (k₁.val.2.1 : ↥(GSpin d.QW)) = k₂.val.2.1 :=
        congrArg (fun p => (p.1.val : ↥(GSpin d.QW))) h
      have h2 : (k₁.val.2.2 : ↥(GSpin d.QW)) = k₂.val.2.2 :=
        congrArg (fun p => (p.2.val : ↥(GSpin d.QW))) h
      rw [e1, e1'] at h1
      rw [e2, e2'] at h2
      obtain rfl : c₁ = c₁' := inv_injective (scalarGSpin_injective d.QW h1)
      obtain rfl : c₂ = c₂' := inv_injective (scalarGSpin_injective d.QW h2)
      refine Subtype.ext (Prod.ext (e0.trans e0'.symm) (Prod.ext ?_ ?_))
      · exact Subtype.ext (e1.trans e1'.symm)
      · exact Subtype.ext (e2.trans e2'.symm)
    · rintro ⟨s₁, s₂⟩
      obtain ⟨c₁, hc₁⟩ := Subgroup.mem_subgroupOf.1 s₁.property
      obtain ⟨c₂, hc₂⟩ := Subgroup.mem_subgroupOf.1 s₂.property
      refine ⟨d.kerMk hx (c₁⁻¹, c₂⁻¹), Prod.ext (Subtype.ext (Subtype.ext ?_))
        (Subtype.ext (Subtype.ext ?_))⟩
      · change scalarGSpin d.QW (c₁⁻¹)⁻¹ = (s₁.val : ↥(GSpin d.QW))
        rw [inv_inv, hc₁]
      · change scalarGSpin d.QW (c₂⁻¹)⁻¹ = (s₂.val : ↥(GSpin d.QW))
        rw [inv_inv, hc₂]
  have hopen : IsOpenMap φ := φ.isOpenMap_of_sigmaCompact hbij.2 hcont
  let e := MulEquiv.ofBijective φ hbij
  exact
    { toMulEquiv := e
      continuous_toFun := hcont
      continuous_invFun := continuous_def.2 fun U hU => by
        change IsOpen (e.toEquiv.symm ⁻¹' U)
        rw [← Equiv.image_eq_preimage_symm]
        exact hopen U hU }

/-- **`fixEmbed` identifies `L'.AGx g' ≃ₜ* L.AGx y`** whenever `L.AMF = L'.AMF.map (fixEmbed hx)`
at a regular read point `y = centProd (g', s₁, s₂)` (`isClosedEmbedding_fixEmbed`). -/
def agxEquivOfAMF {L' : (d.restrictFix x hx).ReducedLeviDatum} {L : d.ReducedLeviDatum}
    (hAMF : L.AMF = L'.AMF.map (d.fixEmbed hx))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie) :
    ↥(L'.AGx g') ≃ₜ* ↥(L.AGx (d.centProd hx (g', (s₁, s₂)))) := by
  let y := d.centProd hx (g', (s₁, s₂))
  have hmem_cent : ∀ a' : ↥(L'.AGx g'), d.fixEmbed hx a'.val.val ∈ d.centG y := fun a' => by
    have hc1 : Commute a'.val.val g' := Subgroup.mem_centralizer_singleton_iff.1 a'.val.property
    have hp : Commute (a'.val.val, (1 : ↥(d.torusOf x) × ↥(d.torusOf x))) (g', (s₁, s₂)) :=
      Prod.ext hc1.eq (Commute.one_left _)
    rw [fixEmbed_eq_centProd]
    exact Subgroup.mem_centralizer_singleton_iff.2 (hp.map (d.centProd hx)).eq
  let φ : ↥(L'.AGx g') →* ↥(L.AGx y) :=
    { toFun := fun a' => ⟨⟨d.fixEmbed hx a'.val.val, hmem_cent a'⟩,
        ReducedLeviDatum.mem_AGx.2 (hAMF.symm ▸
          Subgroup.mem_map_of_mem _ (ReducedLeviDatum.mem_AGx.1 a'.property))⟩
      map_one' := Subtype.ext (Subtype.ext (map_one (d.fixEmbed hx)))
      map_mul' := fun _ _ => Subtype.ext (Subtype.ext (map_mul (d.fixEmbed hx) _ _)) }
  have hbij : Function.Bijective φ := by
    constructor
    · intro a₁ a₂ h
      have he : d.fixEmbed hx a₁.val.val = d.fixEmbed hx a₂.val.val :=
        congrArg (fun u : ↥(L.AGx y) => u.val.val) h
      exact Subtype.ext (Subtype.ext ((isClosedEmbedding_fixEmbed hx).injective he))
    · intro a
      have haA : a.val.val ∈ L'.AMF.map (d.fixEmbed hx) :=
        hAMF ▸ ReducedLeviDatum.mem_AGx.1 a.property
      obtain ⟨a', ha'A, ha'eq⟩ := haA
      have hg'y : d.centProd hx (g', 1) ∈ d.centG y := by
        have hp : Commute (g', (1 : ↥(d.torusOf x) × ↥(d.torusOf x))) (g', (s₁, s₂)) :=
          Prod.ext rfl (Commute.one_left _)
        exact Subgroup.mem_centralizer_singleton_iff.2 (hp.map (d.centProd hx)).eq
      have hca : Commute (d.centProd hx (a', 1)) (d.centProd hx (g', 1)) := by
        rw [← fixEmbed_eq_centProd, ha'eq]
        exact commute_of_mem_centG hyreg a.val.property hg'y
      have ha'g' : a' ∈ (d.restrictFix x hx).centG g' :=
        Subgroup.mem_centralizer_singleton_iff.2
          (d.commute_fst_of_commute_centProd hx (a', 1) g' hca)
      exact ⟨⟨⟨a', ha'g'⟩, ReducedLeviDatum.mem_AGx.2 ha'A⟩, Subtype.ext (Subtype.ext ha'eq)⟩
  let e := MulEquiv.ofBijective φ hbij
  have hind : Topology.IsInducing (e : ↥(L'.AGx g') → ↥(L.AGx y)) := by
    refine (Topology.IsInducing.of_comp_iff
      (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal)).1 ?_
    change Topology.IsInducing (d.fixEmbed hx ∘
      ((Subtype.val : ↥((d.restrictFix x hx).centG g') → _) ∘
        (Subtype.val : ↥(L'.AGx g') → _)))
    exact (isClosedEmbedding_fixEmbed hx).isEmbedding.isInducing.comp
      (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal)
  exact
    { toMulEquiv := e
      continuous_toFun := hind.continuous
      continuous_invFun := hind.continuous_iff.2 (by
        have hcomp : (e : ↥(L'.AGx g') → ↥(L.AGx y)) ∘ (e.symm : ↥(L.AGx y) → ↥(L'.AGx g')) = id :=
          funext e.apply_symm_apply
        change Continuous ((e : ↥(L'.AGx g') → ↥(L.AGx y)) ∘
          (e.symm : ↥(L.AGx y) → ↥(L'.AGx g')))
        rw [hcomp]; exact continuous_id) }

@[simp] theorem coe_agxEquivOfAMF {L' : (d.restrictFix x hx).ReducedLeviDatum}
    {L : d.ReducedLeviDatum} (hAMF : L.AMF = L'.AMF.map (d.fixEmbed hx))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie) (a' : ↥(L'.AGx g')) :
    (agxEquivOfAMF hAMF hyreg a').val.val = d.fixEmbed hx a'.val.val := rfl

/-- **Splitting of the split-centre short exact sequence**:
`L.AGx y × kerCentProd ≃ₜ* L'.AGx g' × (F^× × F^×)`, carrying `(a, k)` to
`(eAGx⁻¹(a) · k₁, (k₂, k₃))`. -/
def agxProdEquivOfAMF {L' : (d.restrictFix x hx).ReducedLeviDatum} {L : d.ReducedLeviDatum}
    (hAMF : L.AMF = L'.AMF.map (d.fixEmbed hx))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie) :
    (↥(L.AGx (d.centProd hx (g', (s₁, s₂)))) × ↥(d.kerCentProd hx)) ≃ₜ*
      (↥(L'.AGx g') × (↥(d.scalarsIn (d.torusOf x)) × ↥(d.scalarsIn (d.torusOf x)))) := by
  have hk1 : ∀ k : ↥(d.kerCentProd hx),
      k.val.1 ∈ (d.restrictFix x hx).centG g' ∧ k.val.1 ∈ L'.AMF := fun k => by
    obtain ⟨c₁, c₂, e0, -, -⟩ := (d.centProd_eq_one_iff hx k.val.1 k.val.2).1 k.property
    rw [e0]
    refine ⟨Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext (Units.ext
        ((d.restrictFix x hx).scalarPair_commute c₁ c₂ _))),
      L'.scalarPair_mem_AMF c₁ c₂⟩
  let k1 : ↥(d.kerCentProd hx) →* ↥(L'.AGx g') :=
    { toFun := fun k => ⟨⟨k.val.1, (hk1 k).1⟩, ReducedLeviDatum.mem_AGx.2 (hk1 k).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hk1_cont : Continuous k1 :=
    ((_root_.continuous_fst.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
  have hcommA : ∀ (a' : ↥(L'.AGx g')) (k : ↥(d.kerCentProd hx)), Commute a' (k1 k) := fun a' k => by
    obtain ⟨c₁, c₂, e0, -, -⟩ := (d.centProd_eq_one_iff hx k.val.1 k.val.2).1 k.property
    have hG : Commute a'.val.val k.val.1 := by
      rw [e0]; exact Subtype.ext (Units.ext ((d.restrictFix x hx).scalarPair_commute c₁ c₂ _).symm)
    exact Subtype.ext (Subtype.ext hG.eq)
  exact shearMulEquiv (agxEquivOfAMF hAMF hyreg) (d.kerScalarsEquiv hx) k1 hk1_cont hcommA

/-- **Measure match on the split centres with constant `1`**: `agxProdEquivOfAMF` carries
`μA_y ⊗ kerDc` to `μA' ⊗ txDcA ⊗ txDcA` whenever `μA_y` and `μA'` are the Haar measures giving
`L.AGxOne y` and `L'.AGxOne g'` measure `1`. -/
theorem map_agxProdEquivOfAMF_measure {L' : (d.restrictFix x hx).ReducedLeviDatum}
    {L : d.ReducedLeviDatum} (hAMF : L.AMF = L'.AMF.map (d.fixEmbed hx))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    {μAy : Measure ↥(L.AGx (d.centProd hx (g', (s₁, s₂))))} [μAy.IsHaarMeasure]
    (hAy1 : μAy (L.AGxOne (d.centProd hx (g', (s₁, s₂))) : Set _) = 1)
    {μA' : Measure ↥(L'.AGx g')} [μA'.IsHaarMeasure]
    (hA'1 : μA' (L'.AGxOne g' : Set _) = 1) :
    (μAy.prod (d.kerDc hx)).map (agxProdEquivOfAMF hAMF hyreg) =
      μA'.prod ((d.txDcA x).prod (d.txDcA x)) := by
  let y := d.centProd hx (g', (s₁, s₂))
  let Ψ := agxProdEquivOfAMF hAMF hyreg
  have := d.locallyCompactSpace_centG y
  have := (d.restrictFix x hx).locallyCompactSpace_centG g'
  have : LocallyCompactSpace ↥(L.AGx y) := (L.isClosed_AGx y).locallyCompactSpace
  have : LocallyCompactSpace ↥(L'.AGx g') := (L'.isClosed_AGx g').locallyCompactSpace
  have := d.locallyCompactSpace_scalarsIn_torusOf x
  -- Unique maximal compact subgroups on both sides of `Ψ`.
  let K_dom : Subgroup (↥(L.AGx y) × ↥(d.kerCentProd hx)) := (L.AGxOne y).prod (d.kerUnits hx)
  let K_cod : Subgroup (↥(L'.AGx g') ×
      (↥(d.scalarsIn (d.torusOf x)) × ↥(d.scalarsIn (d.torusOf x)))) :=
    (L'.AGxOne g').prod ((d.txUnitScalars x).prod (d.txUnitScalars x))
  have hK_dom_c : IsCompact (K_dom : Set (↥(L.AGx y) × ↥(d.kerCentProd hx))) := by
    rw [Subgroup.coe_prod]; exact (L.isCompact_AGxOne y).prod (d.isCompact_kerUnits hx)
  have hK_cod_c : IsCompact (K_cod : Set (↥(L'.AGx g') ×
      (↥(d.scalarsIn (d.torusOf x)) × ↥(d.scalarsIn (d.torusOf x))))) := by
    rw [Subgroup.coe_prod, Subgroup.coe_prod]
    exact (L'.isCompact_AGxOne g').prod
      ((d.isCompact_txUnitScalars x).prod (d.isCompact_txUnitScalars x))
  have hK_dom_max : ∀ K' : Subgroup (↥(L.AGx y) × ↥(d.kerCentProd hx)),
      IsCompact (K' : Set (↥(L.AGx y) × ↥(d.kerCentProd hx))) → K' ≤ K_dom := fun K' hK' => by
    have h1 : K'.map (MonoidHom.fst _ _) ≤ L.AGxOne y :=
      L.le_AGxOne_of_isCompact y _ (by
        rw [Subgroup.coe_map]; exact hK'.image _root_.continuous_fst)
    have h2 : K'.map (MonoidHom.snd _ _) ≤ d.kerUnits hx :=
      d.le_kerUnits_of_isCompact hx _ (by
        rw [Subgroup.coe_map]; exact hK'.image _root_.continuous_snd)
    exact fun p hp => ⟨h1 ⟨p, hp, rfl⟩, h2 ⟨p, hp, rfl⟩⟩
  have hK_cod_max : ∀ K' : Subgroup (↥(L'.AGx g') ×
        (↥(d.scalarsIn (d.torusOf x)) × ↥(d.scalarsIn (d.torusOf x)))),
      IsCompact (K' : Set (↥(L'.AGx g') ×
        (↥(d.scalarsIn (d.torusOf x)) × ↥(d.scalarsIn (d.torusOf x))))) →
      K' ≤ K_cod := fun K' hK' => by
    have h1 : K'.map (MonoidHom.fst _ _) ≤ L'.AGxOne g' :=
      L'.le_AGxOne_of_isCompact g' _ (by
        rw [Subgroup.coe_map]; exact hK'.image _root_.continuous_fst)
    have h2 : K'.map ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)) ≤ d.txUnitScalars x :=
      d.le_txUnitScalars_of_isCompact x _ (by
        rw [Subgroup.coe_map]; exact hK'.image (_root_.continuous_fst.comp _root_.continuous_snd))
    have h3 : K'.map ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)) ≤ d.txUnitScalars x :=
      d.le_txUnitScalars_of_isCompact x _ (by
        rw [Subgroup.coe_map]; exact hK'.image (_root_.continuous_snd.comp _root_.continuous_snd))
    exact fun p hp => ⟨h1 ⟨p, hp, rfl⟩, h2 ⟨p, hp, rfl⟩, h3 ⟨p, hp, rfl⟩⟩
  -- Hence `Ψ⁻¹(K_cod) = K_dom`.
  have hpre : Ψ ⁻¹' (K_cod : Set (↥(L'.AGx g') ×
        (↥(d.scalarsIn (d.torusOf x)) × ↥(d.scalarsIn (d.torusOf x))))) =
      (K_dom : Set (↥(L.AGx y) × ↥(d.kerCentProd hx))) := by
    have hsub : K_dom.map Ψ.toMonoidHom = K_cod := le_antisymm
      (hK_cod_max _ (by rw [Subgroup.coe_map]; exact hK_dom_c.image Ψ.continuous))
      (fun q hq => by
        have hle : K_cod.map Ψ.symm.toMonoidHom ≤ K_dom :=
          hK_dom_max _ (by rw [Subgroup.coe_map]; exact hK_cod_c.image Ψ.symm.continuous)
        exact ⟨Ψ.symm q, hle ⟨q, hq, rfl⟩, Ψ.apply_symm_apply q⟩)
    refine Set.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · have hp' : Ψ p ∈ K_dom.map Ψ.toMonoidHom := hsub.symm ▸ hp
      obtain ⟨p', hp', he⟩ := hp'
      exact Ψ.injective he ▸ hp'
    · exact hsub ▸ Subgroup.mem_map_of_mem Ψ.toMonoidHom hp
  -- Both measures are left Haar and assign measure `1` to `K_cod`.
  have hmeas_lhs : ((μAy.prod (d.kerDc hx)).map Ψ)
      (K_cod : Set (↥(L'.AGx g') ×
        (↥(d.scalarsIn (d.torusOf x)) × ↥(d.scalarsIn (d.torusOf x))))) = 1 := by
    rw [show ((μAy.prod (d.kerDc hx)).map Ψ) =
        (μAy.prod (d.kerDc hx)).map Ψ.toHomeomorph.toMeasurableEquiv from rfl,
      MeasurableEquiv.map_apply]
    change (μAy.prod (d.kerDc hx)) (Ψ ⁻¹' (K_cod : Set _)) = 1
    rw [hpre]
    change (μAy.prod (d.kerDc hx)) ((L.AGxOne y : Set _) ×ˢ (d.kerUnits hx : Set _)) = 1
    rw [Measure.prod_prod, hAy1, d.kerDc_kerUnits hx, mul_one]
  have hmeas_rhs : (μA'.prod ((d.txDcA x).prod (d.txDcA x)))
      (K_cod : Set (↥(L'.AGx g') ×
        (↥(d.scalarsIn (d.torusOf x)) × ↥(d.scalarsIn (d.torusOf x))))) = 1 := by
    change (μA'.prod ((d.txDcA x).prod (d.txDcA x)))
      ((L'.AGxOne g' : Set _) ×ˢ
        ((d.txUnitScalars x : Set _) ×ˢ (d.txUnitScalars x : Set _))) = 1
    rw [Measure.prod_prod, Measure.prod_prod, hA'1, d.txDcA_txUnitScalars x, mul_one, mul_one]
  -- Avoids `synthInstance` timeout on subgroup of `CentProdDom`.
  have : MeasurableMul ↥(d.kerCentProd hx) := ContinuousMul.measurableMul
  have : (μAy.prod (d.kerDc hx)).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have : ((μAy.prod (d.kerDc hx)).map Ψ).IsHaarMeasure :=
    Ψ.toMulEquiv.isHaarMeasure_map (μAy.prod (d.kerDc hx)) Ψ.continuous Ψ.symm.continuous
  have : ((d.txDcA x).prod (d.txDcA x)).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have : (μA'.prod ((d.txDcA x).prod (d.txDcA x))).IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure _ _
  exact Measure.isMulLeftInvariant_eq_of_apply_eq _ _
    (by rw [hmeas_rhs]; exact one_ne_zero)
    (by rw [hmeas_rhs]; exact ENNReal.one_ne_top)
    (hmeas_lhs.trans hmeas_rhs.symm)

end SplitCentre

/-! ## 3. Centralizer measure comparison and orbital quotient transitivity -/

section MeasureComparison

variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- `G_y(F)` viewed as a subgroup of `G_x(F) = Z_G(diag x)(F)`. -/
def gyInGx (d : GGPData F) (x : ↥(GSpin d.QW)) (y : ↥d.G) :
    Subgroup ↥(Subgroup.centralizer {d.diag x}) :=
  (d.centG y).subgroupOf (Subgroup.centralizer {d.diag x})

theorem isClosed_gyInGx (d : GGPData F) (x : ↥(GSpin d.QW)) (y : ↥d.G) :
    IsClosed (d.gyInGx x y : Set ↥(Subgroup.centralizer {d.diag x})) :=
  (Set.isClosed_centralizer {y}).preimage continuous_subtypeVal

/-- `gyInGx x y ≃ₜ* d.centG y` when `G_y(F) ⊆ G_x(F)`. -/
def gyInGxEquiv {y : ↥d.G} (hGyGx : d.centG y ≤ Subgroup.centralizer {d.diag x}) :
    ↥(d.gyInGx x y) ≃ₜ* ↥(d.centG y) where
  toFun z := ⟨z.val.val, Subgroup.mem_subgroupOf.1 z.property⟩
  invFun z := ⟨⟨z.val, hGyGx z.property⟩, Subgroup.mem_subgroupOf.2 z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

/-- At a regular read point `y = centProd (g', s₁, s₂)`, the preimage of `G_y(F)` under
`centProdCent` is `(G'_x)_{g'}(F) × (Z_{T_x}(s₁) × Z_{T_x}(s₂))`
(`exists_centProd_eq_of_mem_centG`, `kerCentProd_le_center`). -/
theorem centProdCent_comap_gyInGx
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie) :
    (d.gyInGx x (d.centProd hx (g', (s₁, s₂)))).comap (d.centProdCent hx hxss) =
      ((d.restrictFix x hx).centG g').prod
        ((Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x))).prod
          (Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x)))) := by
  ext ⟨h, t₁, t₂⟩
  simp only [Subgroup.mem_comap, gyInGx, Subgroup.mem_subgroupOf, coe_centProdCent,
    Subgroup.mem_prod]
  constructor
  · intro hmem
    obtain ⟨h₀, hh₀, t₁₀, t₂₀, ht₁₀, ht₂₀, heq⟩ :=
      exists_centProd_eq_of_mem_centG hx hxss hyreg hmem
    have hker : ((h₀, (t₁₀, t₂₀))⁻¹ * (h, (t₁, t₂))) ∈ d.kerCentProd hx := by
      change d.centProd hx ((h₀, (t₁₀, t₂₀))⁻¹ * (h, (t₁, t₂))) = 1
      rw [map_mul, map_inv, heq, inv_mul_cancel]
    have hcent := Subgroup.mem_center_iff.1 (d.kerCentProd_le_center hx hker) (g', (s₁, s₂))
    have hc1 : Commute (h₀⁻¹ * h) g' := (Prod.ext_iff.1 hcent).1.symm
    have hc2 : Commute (t₁₀⁻¹ * t₁) s₁ := (Prod.ext_iff.1 (Prod.ext_iff.1 hcent).2).1.symm
    have hc3 : Commute (t₂₀⁻¹ * t₂) s₂ := (Prod.ext_iff.1 (Prod.ext_iff.1 hcent).2).2.symm
    refine ⟨?_, ?_, ?_⟩
    · have : h = h₀ * (h₀⁻¹ * h) := by simp
      rw [this]
      exact ((d.restrictFix x hx).centG g').mul_mem hh₀
        (Subgroup.mem_centralizer_singleton_iff.2 hc1)
    · have : t₁ = t₁₀ * (t₁₀⁻¹ * t₁) := by simp
      rw [this]
      exact (Subgroup.centralizer {s₁}).mul_mem (Subgroup.mem_centralizer_singleton_iff.2 ht₁₀)
        (Subgroup.mem_centralizer_singleton_iff.2 hc2)
    · have : t₂ = t₂₀ * (t₂₀⁻¹ * t₂) := by simp
      rw [this]
      exact (Subgroup.centralizer {s₂}).mul_mem (Subgroup.mem_centralizer_singleton_iff.2 ht₂₀)
        (Subgroup.mem_centralizer_singleton_iff.2 hc3)
  · rintro ⟨hh, ht₁, ht₂⟩
    have hp : Commute (h, (t₁, t₂)) (g', (s₁, s₂)) :=
      Prod.ext (Subgroup.mem_centralizer_singleton_iff.1 hh)
        (Prod.ext (Subgroup.mem_centralizer_singleton_iff.1 ht₁)
          (Subgroup.mem_centralizer_singleton_iff.1 ht₂))
    exact Subgroup.mem_centralizer_singleton_iff.2 (hp.map (d.centProd hx)).eq

/-- Topological group isomorphism identifying the product of the three factor centralizers with
`centProdCent⁻¹(G_y)`. -/
def centProdDomSubEquiv
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie) :
    (↥((d.restrictFix x hx).centG g') ×
        (↥(Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x))) ×
          ↥(Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x))))) ≃ₜ*
      ↥((d.gyInGx x (d.centProd hx (g', (s₁, s₂)))).comap (d.centProdCent hx hxss)) where
  toFun p := ⟨(p.1.val, (p.2.1.val, p.2.2.val)),
    (centProdCent_comap_gyInGx hxss hyreg).symm ▸ ⟨p.1.property, p.2.1.property, p.2.2.property⟩⟩
  invFun u :=
    let hu : u.val ∈ ((d.restrictFix x hx).centG g').prod
        ((Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x))).prod
          (Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x)))) :=
      (centProdCent_comap_gyInGx hxss hyreg) ▸ u.property
    (⟨u.val.1, hu.1⟩, (⟨u.val.2.1, hu.2.1⟩, ⟨u.val.2.2, hu.2.2⟩))
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    ((continuous_subtypeVal.comp _root_.continuous_fst).prodMk
      ((continuous_subtypeVal.comp (_root_.continuous_fst.comp _root_.continuous_snd)).prodMk
        (continuous_subtypeVal.comp (_root_.continuous_snd.comp _root_.continuous_snd)))).subtype_mk
      _
  continuous_invFun :=
    ((_root_.continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
      (((_root_.continuous_fst.comp (_root_.continuous_snd.comp continuous_subtypeVal)).subtype_mk
        _).prodMk
        ((_root_.continuous_snd.comp (_root_.continuous_snd.comp continuous_subtypeVal)).subtype_mk
          _))

/-- `centProd (h, t₁, t₂) ∈ L.AMF` iff `h ∈ L'.AMF` and `t₁, t₂ ∈ F^×`, whenever
`L.AMF = L'.AMF.map (fixEmbed hx)`. -/
private theorem centProd_mem_AMF_iff
    {L' : (d.restrictFix x hx).ReducedLeviDatum} {L : d.ReducedLeviDatum}
    (hAMF : L.AMF = L'.AMF.map (d.fixEmbed hx))
    (h : ↥(d.restrictFix x hx).G) (t₁ t₂ : ↥(d.torusOf x)) :
    d.centProd hx (h, (t₁, t₂)) ∈ L.AMF ↔
      h ∈ L'.AMF ∧ t₁ ∈ d.scalarsIn (d.torusOf x) ∧ t₂ ∈ d.scalarsIn (d.torusOf x) := by
  constructor
  · intro hmem
    have hmem' : d.centProd hx (h, (t₁, t₂)) ∈ L'.AMF.map (d.fixEmbed hx) := hAMF ▸ hmem
    obtain ⟨a', ha', haeq⟩ := hmem'
    have h1 : d.centProd hx (a'⁻¹ * h, (t₁, t₂)) = 1 := by
      have hprod : (a'⁻¹ * h, (t₁, t₂)) =
          (a', (1 : ↥(d.torusOf x) × ↥(d.torusOf x)))⁻¹ * (h, (t₁, t₂)) := by simp
      rw [hprod, map_mul, map_inv, ← fixEmbed_eq_centProd, haeq, inv_mul_cancel]
    obtain ⟨c₁, c₂, e0, e1, e2⟩ := (d.centProd_eq_one_iff hx _ _).1 h1
    have hh : h = a' * (d.restrictFix x hx).scalarPair c₁ c₂ := by
      rw [← e0, mul_inv_cancel_left]
    exact ⟨hh ▸ L'.AMF.mul_mem ha' (L'.scalarPair_mem_AMF c₁ c₂),
      Subgroup.mem_subgroupOf.2 ⟨c₁⁻¹, e1.symm⟩, Subgroup.mem_subgroupOf.2 ⟨c₂⁻¹, e2.symm⟩⟩
  · rintro ⟨hh, ht₁, ht₂⟩
    obtain ⟨c₁, hc₁⟩ := Subgroup.mem_subgroupOf.1 ht₁
    obtain ⟨c₂, hc₂⟩ := Subgroup.mem_subgroupOf.1 ht₂
    have heq : d.centProd hx (h, (t₁, t₂)) =
        d.fixEmbed hx (h * (d.restrictFix x hx).scalarPair c₁ c₂) := by
      have ht : (t₁, t₂) = (d.txScalar x c₁, d.txScalar x c₂) :=
        Prod.ext (Subtype.ext hc₁.symm) (Subtype.ext hc₂.symm)
      have hprod : (h, (d.txScalar x c₁, d.txScalar x c₂)) =
          (h, (1 : ↥(d.torusOf x) × ↥(d.torusOf x))) *
            (1, (d.txScalar x c₁, d.txScalar x c₂)) :=
        Prod.ext (mul_one h).symm (one_mul _).symm
      rw [ht, hprod, map_mul, centProd_one_txScalar hx, ← fixEmbed_eq_centProd,
        ← fixEmbed_scalarPair, ← map_mul]
    rw [heq, hAMF]
    exact Subgroup.mem_map_of_mem _ (L'.AMF.mul_mem hh (L'.scalarPair_mem_AMF c₁ c₂))

/-- Helper: `AyGy ≃ₜ* L.AGx y` via `gyInGxEquiv`. -/
private def ayGyEquiv {L : d.ReducedLeviDatum} {y : ↥d.G}
    (hGyGx : d.centG y ≤ Subgroup.centralizer {d.diag x}) :
    ↥((L.AGx y).comap (gyInGxEquiv hGyGx).toMonoidHom) ≃ₜ* ↥(L.AGx y) where
  toFun a := ⟨gyInGxEquiv hGyGx a.val, a.property⟩
  invFun a := ⟨(gyInGxEquiv hGyGx).symm a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := ((gyInGxEquiv hGyGx).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((gyInGxEquiv hGyGx).symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- Helper: `L'.AGx g' × (F^× × F^×) ≃ₜ* AS` (the preimage of `AyGy` in `S`). -/
private def asDomEquiv
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {L' : (d.restrictFix x hx).ReducedLeviDatum} {L : d.ReducedLeviDatum}
    (hAMF : L.AMF = L'.AMF.map (d.fixEmbed hx))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x}) :
    (↥(L'.AGx g') × (↥(d.scalarsIn (d.torusOf x)) × ↥(d.scalarsIn (d.torusOf x)))) ≃ₜ*
      ↥(((L.AGx (d.centProd hx (g', (s₁, s₂)))).comap (gyInGxEquiv hGyGx).toMonoidHom).comap
        ((d.centProdCent hx hxss).subgroupComap
          (d.gyInGx x (d.centProd hx (g', (s₁, s₂)))))) where
  toFun p := ⟨⟨(p.1.val.val, (p.2.1.val, p.2.2.val)),
      (SetLike.ext_iff.1 (centProdCent_comap_gyInGx hxss hyreg) _).2
        ⟨p.1.val.property, d.scalarsIn_le_txCent x s₁ p.2.1.property,
          d.scalarsIn_le_txCent x s₂ p.2.2.property⟩⟩,
    (centProd_mem_AMF_iff hAMF _ _ _).2 ⟨p.1.property, p.2.1.property, p.2.2.property⟩⟩
  invFun u :=
    (⟨⟨u.val.val.1,
          ((SetLike.ext_iff.1 (centProdCent_comap_gyInGx hxss hyreg) u.val.val).1
            u.val.property).1⟩,
        ((centProd_mem_AMF_iff hAMF u.val.val.1 u.val.val.2.1 u.val.val.2.2).1 u.property).1⟩,
      (⟨u.val.val.2.1,
          ((centProd_mem_AMF_iff hAMF u.val.val.1 u.val.val.2.1 u.val.val.2.2).1 u.property).2.1⟩,
        ⟨u.val.val.2.2,
          ((centProd_mem_AMF_iff hAMF u.val.val.1 u.val.val.2.1 u.val.val.2.2).1 u.property).2.2⟩))
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (((continuous_subtypeVal.comp (continuous_subtypeVal.comp _root_.continuous_fst)).prodMk
      ((continuous_subtypeVal.comp (_root_.continuous_fst.comp _root_.continuous_snd)).prodMk
        (continuous_subtypeVal.comp (_root_.continuous_snd.comp
          _root_.continuous_snd)))).subtype_mk _).subtype_mk _
  continuous_invFun :=
    (((_root_.continuous_fst.comp (continuous_subtypeVal.comp
        continuous_subtypeVal)).subtype_mk _).subtype_mk _).prodMk
      (((_root_.continuous_fst.comp (_root_.continuous_snd.comp (continuous_subtypeVal.comp
          continuous_subtypeVal))).subtype_mk _).prodMk
        ((_root_.continuous_snd.comp (_root_.continuous_snd.comp (continuous_subtypeVal.comp
          continuous_subtypeVal))).subtype_mk _))

/-- Helper: SES integration formula on the split-centre preimage `AS → AyGy` with constant `1`. -/
private theorem integral_agxInS_ses
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {L' : (d.restrictFix x hx).ReducedLeviDatum} {L : d.ReducedLeviDatum}
    (hAMF : L.AMF = L'.AMF.map (d.fixEmbed hx))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x})
    {μAy : Measure ↥(L.AGx (d.centProd hx (g', (s₁, s₂))))} [μAy.IsHaarMeasure]
    (hAy1 : μAy (L.AGxOne (d.centProd hx (g', (s₁, s₂))) : Set _) = 1)
    {μA' : Measure ↥(L'.AGx g')} [μA'.IsHaarMeasure]
    (hA'1 : μA' (L'.AGxOne g' : Set _) = 1)
    (sA : ↥((L.AGx (d.centProd hx (g', (s₁, s₂)))).comap (gyInGxEquiv hGyGx).toMonoidHom) →
      ↥(((L.AGx (d.centProd hx (g', (s₁, s₂)))).comap (gyInGxEquiv hGyGx).toMonoidHom).comap
        ((d.centProdCent hx hxss).subgroupComap (d.gyInGx x (d.centProd hx (g', (s₁, s₂)))))))
    (hsA : ∀ a, ((d.centProdCent hx hxss).subgroupComap
      (d.gyInGx x (d.centProd hx (g', (s₁, s₂))))).subgroupComap _ (sA a) = a)
    (f : ↥(((L.AGx (d.centProd hx (g', (s₁, s₂)))).comap (gyInGxEquiv hGyGx).toMonoidHom).comap
        ((d.centProdCent hx hxss).subgroupComap (d.gyInGx x (d.centProd hx (g', (s₁, s₂)))))) →
      ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫ u, f u ∂((μA'.prod ((d.txDcA x).prod (d.txDcA x))).map
        (asDomEquiv hxss hAMF hyreg hGyGx)) =
      ∫ a, ∫ k, f (sA a * ((d.isSES_centProdCent hx hxss).comap (d.isClosed_gyInGx x
        (d.centProd hx (g', (s₁, s₂))))).comapIncl _ k) ∂(d.kerDc hx)
        ∂(μAy.map (ayGyEquiv hGyGx).symm) := by
  let y := d.centProd hx (g', (s₁, s₂))
  let HS := (d.isSES_centProdCent hx hxss).comap (d.isClosed_gyInGx x y)
  let AyGy := (L.AGx y).comap (gyInGxEquiv hGyGx).toMonoidHom
  let Ψ := agxProdEquivOfAMF hAMF hyreg
  let eAy := ayGyEquiv (L := L) hGyGx
  let eAS := asDomEquiv hxss hAMF hyreg hGyGx
  -- Step 1: rewrite the domain measure via `map_agxProdEquivOfAMF_measure` and apply Fubini.
  have hmap := map_agxProdEquivOfAMF_measure hAMF hyreg hAy1 hA'1
  have hcomp_emb : MeasurableEmbedding (eAS ∘ Ψ) :=
    eAS.toHomeomorph.measurableEmbedding.comp Ψ.toHomeomorph.measurableEmbedding
  have hmeas_eq : (μA'.prod ((d.txDcA x).prod (d.txDcA x))).map eAS =
      (μAy.prod (d.kerDc hx)).map (eAS ∘ Ψ) := by
    rw [← hmap, Measure.map_map (f := (Ψ : _ → _)) (g := (eAS : _ → _))
      eAS.continuous.measurable Ψ.continuous.measurable]
  rw [hmeas_eq, hcomp_emb.integral_map]
  have hfc_comp : HasCompactSupport (f ∘ (eAS ∘ Ψ)) :=
    hfc.comp_homeomorph (Ψ.toHomeomorph.trans eAS.toHomeomorph)
  have hf_comp : Continuous (f ∘ (eAS ∘ Ψ)) := hf.comp (eAS.continuous.comp Ψ.continuous)
  have : SigmaFinite μAy := inferInstance
  have : SigmaFinite (d.kerDc hx) := inferInstance
  have : IsFiniteMeasureOnCompacts (μAy.prod (d.kerDc hx)) := inferInstance
  have heAy_emb : MeasurableEmbedding (eAy.symm : _ → _) :=
    eAy.symm.toHomeomorph.measurableEmbedding
  rw [integral_prod (fun p => f ((eAS ∘ Ψ) p)) (hf_comp.integrable_of_hasCompactSupport hfc_comp),
    heAy_emb.integral_map]
  -- Step 2: on each fibre `a`, `eAS (Ψ (a, 1))` differs from `sA (eAy.symm a)` by `k₀ ∈ ker`.
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only [Function.comp_apply]
  have hproj1 : ((d.centProdCent hx hxss).subgroupComap (d.gyInGx x y)).subgroupComap AyGy
      (eAS (Ψ (a, 1))) = eAy.symm a := by
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    have hΨ1 : Ψ (a, 1) = ((agxEquivOfAMF hAMF hyreg).symm a, 1) := by
      rw [show Ψ = agxProdEquivOfAMF hAMF hyreg from rfl, agxProdEquivOfAMF, shearMulEquiv_apply,
        map_one, mul_one, map_one]
    rw [hΨ1]
    change d.centProd hx (((agxEquivOfAMF hAMF hyreg).symm a).val.val,
      (1 : ↥(d.torusOf x) × ↥(d.torusOf x))) = a.val.val
    rw [← fixEmbed_eq_centProd]
    exact congrArg (fun u : ↥(L.AGx y) => u.val.val)
      ((agxEquivOfAMF hAMF hyreg).apply_symm_apply a)
  have hproj_diff : ((d.centProdCent hx hxss).subgroupComap (d.gyInGx x y)).subgroupComap AyGy
      ((sA (eAy.symm a))⁻¹ * eAS (Ψ (a, 1))) = 1 := by
    rw [map_mul, map_inv, hsA, hproj1, inv_mul_cancel]
  have hker : ((sA (eAy.symm a))⁻¹ * eAS (Ψ (a, 1))).val.val ∈ d.kerCentProd hx :=
    congrArg (fun u : ↥AyGy => u.val.val.val) hproj_diff
  let k₀ : ↥(d.kerCentProd hx) := ⟨((sA (eAy.symm a))⁻¹ * eAS (Ψ (a, 1))).val.val, hker⟩
  have hmul : ∀ k : ↥(d.kerCentProd hx),
      eAS (Ψ (a, k)) = sA (eAy.symm a) * HS.comapIncl AyGy (k₀ * k) := fun k => by
    have hPsi : eAS (Ψ (a, k)) = eAS (Ψ (a, 1)) * HS.comapIncl AyGy k := by
      refine Subtype.ext (Subtype.ext ?_)
      have hΨ1 : Ψ (a, 1) = ((agxEquivOfAMF hAMF hyreg).symm a, 1) := by
        rw [show Ψ = agxProdEquivOfAMF hAMF hyreg from rfl, agxProdEquivOfAMF, shearMulEquiv_apply,
          map_one, mul_one, map_one]
      have hΨk : (eAS (Ψ (a, k))).val.val =
          (((agxEquivOfAMF hAMF hyreg).symm a).val.val * k.val.1, (k.val.2.1, k.val.2.2)) := by
        rw [show Ψ = agxProdEquivOfAMF hAMF hyreg from rfl, agxProdEquivOfAMF, shearMulEquiv_apply]
        rfl
      rw [hΨk, hΨ1]
      exact Prod.ext rfl (Prod.ext (one_mul _).symm (one_mul _).symm)
    have hk0 : sA (eAy.symm a) * HS.comapIncl AyGy k₀ = eAS (Ψ (a, 1)) := by
      refine Subtype.ext (Subtype.ext ?_)
      change (sA (eAy.symm a)).val.val *
          ((sA (eAy.symm a)).val.val⁻¹ * (eAS (Ψ (a, 1))).val.val) =
        (eAS (Ψ (a, 1))).val.val
      rw [mul_inv_cancel_left]
    rw [hPsi, map_mul, ← mul_assoc, hk0]
  simp_rw [hmul]
  -- Avoids `synthInstance` timeout on subgroup of `CentProdDom`.
  have : MeasurableMul ↥(d.kerCentProd hx) := ContinuousMul.measurableMul
  exact integral_mul_left_eq_self
    (fun k => f (sA (eAy.symm a) * HS.comapIncl AyGy k)) k₀

/-- Helper: product of two centralizer Weil measures on `F^×\Z_{T_x}(s₁)` and `F^×\Z_{T_x}(s₂)`
gives a probability Weil measure on `(F^× × F^×)\(Z_{T_x}(s₁) × Z_{T_x}(s₂))`. -/
private theorem exists_isWeilMeasure_txCent_prod
    {s₁ s₂ : ↥(d.torusOf x)}
    (hc₁ : ∀ a b : ↥(d.torusOf x), Commute a s₁ → Commute b s₁ → Commute a b)
    (hc₂ : ∀ a b : ↥(d.torusOf x), Commute a s₂ → Commute b s₂ → Commute a b)
    {μ₁ : Measure ↥(Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x)))}
    {μ₂ : Measure ↥(Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x)))}
    (hμ₁ : d.IsTxCentDcMeasure x s₁ μ₁) (hμ₂ : d.IsTxCentDcMeasure x s₂ μ₂) :
    ∃ m₁₂ : Measure (CosetSpace ((Subgroup.inclusion (d.scalarsIn_le_txCent x s₁)).prodMap
        (Subgroup.inclusion (d.scalarsIn_le_txCent x s₂)))),
      IsWeilMeasure ((Subgroup.inclusion (d.scalarsIn_le_txCent x s₁)).prodMap
          (Subgroup.inclusion (d.scalarsIn_le_txCent x s₂)))
        (μ₁.prod μ₂) ((d.txDcA x).prod (d.txDcA x)) m₁₂ ∧
      m₁₂ Set.univ = 1 := by
  have := locallyCompactSpace_txCent d x s₁
  have := locallyCompactSpace_txCent d x s₂
  have := d.locallyCompactSpace_scalarsIn_torusOf x
  have : SecondCountableTopology ↥(Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x))) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology ↥(Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x))) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology ↥(d.scalarsIn (d.torusOf x)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : MeasurableMul ↥(d.scalarsIn (d.torusOf x)) := ContinuousMul.measurableMul
  obtain ⟨hμ₁H, m₁, hm₁W, hm₁1⟩ := hμ₁
  obtain ⟨hμ₂H, m₂, hm₂W, hm₂1⟩ := hμ₂
  have := isMulRightInvariant_txCent hc₁ μ₁
  have := isMulRightInvariant_txCent hc₂ μ₂
  have := isMulRightInvariant_txDcA d x
  have : IsFiniteMeasure m₁ := ⟨by rw [hm₁1]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure m₂ := ⟨by rw [hm₂1]; exact ENNReal.one_lt_top⟩
  have : SigmaFinite m₁ := IsFiniteMeasure.toSigmaFinite m₁
  have : SigmaFinite m₂ := IsFiniteMeasure.toSigmaFinite m₂
  have : SFinite m₂ := inferInstance
  have hemb1 : IsClosedEmbedding (Subgroup.inclusion (d.scalarsIn_le_txCent x s₁)) :=
    (IsClosedEmbedding.of_comp_iff (Set.isClosed_centralizer {s₁}).isClosedEmbedding_subtypeVal).1
      (d.isClosed_scalarsIn_torusOf x).isClosedEmbedding_subtypeVal
  have hemb2 : IsClosedEmbedding (Subgroup.inclusion (d.scalarsIn_le_txCent x s₂)) :=
    (IsClosedEmbedding.of_comp_iff (Set.isClosed_centralizer {s₂}).isClosedEmbedding_subtypeVal).1
      (d.isClosed_scalarsIn_torusOf x).isClosedEmbedding_subtypeVal
  let e12 := CosetSpace.prodHomeomorph (Subgroup.inclusion (d.scalarsIn_le_txCent x s₁))
    (Subgroup.inclusion (d.scalarsIn_le_txCent x s₂))
  refine ⟨(m₁.prod m₂).map e12,
    isWeilMeasure_prod hemb1 hemb2 hm₁W hm₂W e12 (CosetSpace.prodHomeomorph_mk _ _), ?_⟩
  rw [Measure.map_apply e12.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, hm₁1, hm₂1, mul_one]

/-- Helper: transport the product Weil measure on `(L'.AGx g' × F^× × F^×)\(G'_{g'} × T₁ × T₂)`
to a probability Weil measure on `AS\S`. -/
private theorem exists_isWeilMeasure_as_mass_one
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {L' : (d.restrictFix x hx).ReducedLeviDatum} {L : d.ReducedLeviDatum}
    (hAMF : L.AMF = L'.AMF.map (d.fixEmbed hx))
    {g' : ↥(d.restrictFix x hx).G} (hL' : L'.IsMx g')
    {s₁ s₂ : ↥(d.torusOf x)} (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x})
    (hc₁ : ∀ a b : ↥(d.torusOf x), Commute a s₁ → Commute b s₁ → Commute a b)
    (hc₂ : ∀ a b : ↥(d.torusOf x), Commute a s₂ → Commute b s₂ → Commute a b)
    {μ₁ : Measure ↥(Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x)))}
    {μ₂ : Measure ↥(Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x)))}
    (hμ₁ : d.IsTxCentDcMeasure x s₁ μ₁) (hμ₂ : d.IsTxCentDcMeasure x s₂ μ₂)
    {μA' : Measure ↥(L'.AGx g')} [μA'.IsHaarMeasure]
    {m' : Measure (CosetSpace (L'.AGx g').subtype)}
    (hm'W : IsWeilMeasure (L'.AGx g').subtype (L'.dcMeasure g') μA' m')
    (hm'1 : m' Set.univ = 1) :
    ∃ mS : Measure (CosetSpace (((L.AGx (d.centProd hx (g', (s₁, s₂)))).comap
        (gyInGxEquiv hGyGx).toMonoidHom).comap
        ((d.centProdCent hx hxss).subgroupComap
          (d.gyInGx x (d.centProd hx (g', (s₁, s₂)))))).subtype),
      IsWeilMeasure _ (((L'.dcMeasure g').prod (μ₁.prod μ₂)).map (centProdDomSubEquiv hxss hyreg))
        ((μA'.prod ((d.txDcA x).prod (d.txDcA x))).map (asDomEquiv hxss hAMF hyreg hGyGx)) mS ∧
        mS Set.univ = 1 := by
  let y := d.centProd hx (g', (s₁, s₂))
  let Gy := d.gyInGx x y
  let S := Gy.comap (d.centProdCent hx hxss)
  let eGy := gyInGxEquiv hGyGx
  let eS := centProdDomSubEquiv hxss hyreg
  let T₁ := Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x))
  let T₂ := Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x))
  let AyGy : Subgroup ↥Gy := (L.AGx y).comap eGy.toMonoidHom
  let AS := AyGy.comap ((d.centProdCent hx hxss).subgroupComap Gy)
  let eAS := asDomEquiv hxss hAMF hyreg hGyGx
  -- Step 1: local compactness, second countability, and right-invariance of factor measures.
  -- Local `SecondCountableTopology` and `MeasurableMul` avoid `synthInstance` backtracking on
  -- subgroup subtypes of `G` and `torusOf` under `Prod.instMeasurableMul`.
  have := locallyCompactSpace_txCent d x s₁
  have := locallyCompactSpace_txCent d x s₂
  have := d.locallyCompactSpace_scalarsIn_torusOf x
  have := (d.restrictFix x hx).locallyCompactSpace_centG g'
  have : LocallyCompactSpace ↥(L'.AGx g') := (L'.isClosed_AGx g').locallyCompactSpace
  have : SecondCountableTopology ↥T₁ := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology ↥T₂ := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology ↥(d.scalarsIn (d.torusOf x)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology ↥((d.restrictFix x hx).centG g') :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology ↥(L'.AGx g') := TopologicalSpace.Subtype.secondCountableTopology _
  have : MeasurableMul ↥(d.scalarsIn (d.torusOf x)) := ContinuousMul.measurableMul
  have : MeasurableMul ↥(L'.AGx g') := ContinuousMul.measurableMul
  have : MeasurableMul ↥((d.restrictFix x hx).centG g') := ContinuousMul.measurableMul
  have : MeasurableMul ↥T₁ := ContinuousMul.measurableMul
  have : MeasurableMul ↥T₂ := ContinuousMul.measurableMul
  have : μ₁.IsHaarMeasure := hμ₁.1
  have : μ₂.IsHaarMeasure := hμ₂.1
  have hdc' : L'.IsDcMeasure g' (L'.dcMeasure g') :=
    ReducedLeviDatum.isDcMeasure_dcMeasure hL'.exists_isDcMeasure
  have : (L'.dcMeasure g').IsHaarMeasure := hdc'.1
  have : (L'.dcMeasure g').IsMulRightInvariant :=
    isMulRightInvariant_of_mem_regularSet hL'.regular _
  have : μA'.IsMulRightInvariant := isMulRightInvariant_of_le_centG hL'.regular (L'.AGx g') μA'
  have := isMulRightInvariant_txCent hc₁ μ₁
  have := isMulRightInvariant_txCent hc₂ μ₂
  have := isMulRightInvariant_txDcA d x
  have : (μ₁.prod μ₂).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have : (μ₁.prod μ₂).IsMulRightInvariant := Measure.prod.instIsMulRightInvariant
  have : ((d.txDcA x).prod (d.txDcA x)).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have : ((d.txDcA x).prod (d.txDcA x)).IsMulRightInvariant :=
    Measure.prod.instIsMulRightInvariant
  have : (μA'.prod ((d.txDcA x).prod (d.txDcA x))).IsMulRightInvariant :=
    Measure.prod.instIsMulRightInvariant
  -- Step 2: combine `m'` with the `T₁ × T₂` product Weil measure and transport to `AS\S`.
  obtain ⟨m₁₂, hm12W, hm12_univ⟩ := exists_isWeilMeasure_txCent_prod hc₁ hc₂ hμ₁ hμ₂
  have : IsFiniteMeasure m' := ⟨by rw [hm'1]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure m₁₂ := ⟨by rw [hm12_univ]; exact ENNReal.one_lt_top⟩
  have : SigmaFinite m' := IsFiniteMeasure.toSigmaFinite m'
  have : SigmaFinite m₁₂ := IsFiniteMeasure.toSigmaFinite m₁₂
  have : SFinite m₁₂ := inferInstance
  have hemb1 : IsClosedEmbedding (Subgroup.inclusion (d.scalarsIn_le_txCent x s₁)) :=
    (IsClosedEmbedding.of_comp_iff (Set.isClosed_centralizer {s₁}).isClosedEmbedding_subtypeVal).1
      (d.isClosed_scalarsIn_torusOf x).isClosedEmbedding_subtypeVal
  have hemb2 : IsClosedEmbedding (Subgroup.inclusion (d.scalarsIn_le_txCent x s₂)) :=
    (IsClosedEmbedding.of_comp_iff (Set.isClosed_centralizer {s₂}).isClosedEmbedding_subtypeVal).1
      (d.isClosed_scalarsIn_torusOf x).isClosedEmbedding_subtypeVal
  let eAll := CosetSpace.prodHomeomorph (L'.AGx g').subtype
    ((Subgroup.inclusion (d.scalarsIn_le_txCent x s₁)).prodMap
      (Subgroup.inclusion (d.scalarsIn_le_txCent x s₂)))
  have hmAllW := isWeilMeasure_prod (L'.isClosedEmbedding_AGx g') (hemb1.prodMap hemb2)
    hm'W hm12W eAll (CosetSpace.prodHomeomorph_mk _ _)
  have hιAS : ∀ p, AS.subtype (eAS p) = eS (((L'.AGx g').subtype.prodMap
      ((Subgroup.inclusion (d.scalarsIn_le_txCent x s₁)).prodMap
        (Subgroup.inclusion (d.scalarsIn_le_txCent x s₂)))) p) := fun _ => rfl
  let eAS_S := CosetSpace.mapHomeomorph
    ((L'.AGx g').subtype.prodMap ((Subgroup.inclusion (d.scalarsIn_le_txCent x s₁)).prodMap
      (Subgroup.inclusion (d.scalarsIn_le_txCent x s₂)))) AS.subtype eAS.toMulEquiv eS hιAS
  -- Step 3: total mass is `1 * 1 = 1`.
  refine ⟨(((m'.prod m₁₂).map eAll).map eAS_S), hmAllW.map eAS eS hιAS, ?_⟩
  rw [Measure.map_apply eAS_S.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
    Measure.map_apply eAll.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, hm'1, hm12_univ, one_mul]

/-- Helper core for `integral_dcMeasure_centProd_of_AMF` taking commutativity of `Z_{T_x}(sᵢ)`
explicitly. -/
private theorem integral_dcMeasure_centProd_core
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {L' : (d.restrictFix x hx).ReducedLeviDatum} {L : d.ReducedLeviDatum}
    (hAMF : L.AMF = L'.AMF.map (d.fixEmbed hx))
    {g' : ↥(d.restrictFix x hx).G} (hL' : L'.IsMx g')
    {s₁ s₂ : ↥(d.torusOf x)} (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x})
    (hc₁ : ∀ a b : ↥(d.torusOf x), Commute a s₁ → Commute b s₁ → Commute a b)
    (hc₂ : ∀ a b : ↥(d.torusOf x), Commute a s₂ → Commute b s₂ → Commute a b)
    {μ₁ : Measure ↥(Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x)))}
    {μ₂ : Measure ↥(Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x)))}
    (hμ₁ : d.IsTxCentDcMeasure x s₁ μ₁) (hμ₂ : d.IsTxCentDcMeasure x s₂ μ₂)
    (σ : ↥(d.gyInGx x (d.centProd hx (g', (s₁, s₂)))) →
      ↥((d.gyInGx x (d.centProd hx (g', (s₁, s₂)))).comap (d.centProdCent hx hxss)))
    (hσ : ∀ z, (d.centProdCent hx hxss).subgroupComap
      (d.gyInGx x (d.centProd hx (g', (s₁, s₂)))) (σ z) = z)
    (ψ : ↥((d.gyInGx x (d.centProd hx (g', (s₁, s₂)))).comap (d.centProdCent hx hxss)) → ℝ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∫ u, ψ u ∂(((L'.dcMeasure g').prod (μ₁.prod μ₂)).map (centProdDomSubEquiv hxss hyreg)) =
      ∫ z, ∫ k, ψ (σ z * (d.isSES_centProdCent hx hxss).comapIncl
        (d.gyInGx x (d.centProd hx (g', (s₁, s₂)))) k) ∂(d.kerDc hx)
        ∂((L.dcMeasure (d.centProd hx (g', (s₁, s₂)))).map (gyInGxEquiv hGyGx).symm) := by
  let y := d.centProd hx (g', (s₁, s₂))
  let H := d.isSES_centProdCent hx hxss
  let Gy := d.gyInGx x y
  let S := Gy.comap (d.centProdCent hx hxss)
  let HS := H.comap (d.isClosed_gyInGx x y)
  let eGy := gyInGxEquiv hGyGx
  let eS := centProdDomSubEquiv hxss hyreg
  -- Step 1: set up local compactness and Haar/right-invariance of `μS` on `S`.
  have hScl : IsClosed (S : Set (d.CentProdDom hx)) :=
    (d.isClosed_gyInGx x y).preimage H.isOpenQuotientMap.continuous
  have : LocallyCompactSpace ↥S := hScl.locallyCompactSpace
  have : LocallyCompactSpace ↥Gy := (d.isClosed_gyInGx x y).locallyCompactSpace
  have := locallyCompactSpace_txCent d x s₁
  have := locallyCompactSpace_txCent d x s₂
  have := d.locallyCompactSpace_scalarsIn_torusOf x
  have := d.locallyCompactSpace_centG y
  have := (d.restrictFix x hx).locallyCompactSpace_centG g'
  have : LocallyCompactSpace ↥(L.AGx y) := (L.isClosed_AGx y).locallyCompactSpace
  -- Avoids `synthInstance` timeout on subgroups of `CentProdDom`.
  have : MeasurableMul ↥S := ContinuousMul.measurableMul
  have : MeasurableMul ↥(d.kerCentProd hx) := ContinuousMul.measurableMul
  have : MeasurableMul ↥((d.restrictFix x hx).centG g') := ContinuousMul.measurableMul
  have : MeasurableMul ↥(Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x))) :=
    ContinuousMul.measurableMul
  have : MeasurableMul ↥(Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x))) :=
    ContinuousMul.measurableMul
  have hdc' : L'.IsDcMeasure g' (L'.dcMeasure g') :=
    ReducedLeviDatum.isDcMeasure_dcMeasure hL'.exists_isDcMeasure
  obtain ⟨hμ'H, μA', m', hμA'H, hμA'1, hm'W, hm'1⟩ := hdc'
  have : μ₁.IsHaarMeasure := hμ₁.1
  have : μ₂.IsHaarMeasure := hμ₂.1
  have : (μ₁.prod μ₂).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have : ((L'.dcMeasure g').prod (μ₁.prod μ₂)).IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure _ _
  let μS : Measure ↥S := ((L'.dcMeasure g').prod (μ₁.prod μ₂)).map eS
  have : μS.IsHaarMeasure := eS.toMulEquiv.isHaarMeasure_map _ eS.continuous eS.symm.continuous
  have hS_comm : ∀ a b : ↥S, Commute a b := fun a b =>
    eS.symm.injective (by
      rw [map_mul, map_mul]
      exact Prod.ext (Subtype.ext (commute_of_mem_centG hL'.regular
          (eS.symm a).1.property (eS.symm b).1.property).eq)
        (Prod.ext (Subtype.ext (hc₁ (eS.symm a).2.1.val (eS.symm b).2.1.val
            (Subgroup.mem_centralizer_singleton_iff.1 (eS.symm a).2.1.property)
            (Subgroup.mem_centralizer_singleton_iff.1 (eS.symm b).2.1.property)).eq)
          (Subtype.ext (hc₂ (eS.symm a).2.2.val (eS.symm b).2.2.val
            (Subgroup.mem_centralizer_singleton_iff.1 (eS.symm a).2.2.property)
            (Subgroup.mem_centralizer_singleton_iff.1 (eS.symm b).2.2.property)).eq)))
  have : μS.IsMulRightInvariant := isMulRightInvariant_of_forall_commute hS_comm μS
  -- Step 2: obtain the quotient Haar measure `ν` on `Gy` satisfying the SES formula for `μS`.
  obtain ⟨c, hc0, hctop, hHS⟩ := HS.exists_integral_eq_integral_smul_haar (d.kerDc hx) μS
  let ν : Measure ↥Gy := c • (Measure.haar : Measure ↥Gy)
  have : ν.IsHaarMeasure := Measure.IsHaarMeasure.smul _ hc0 hctop
  have hGy_comm : ∀ a b : ↥Gy, Commute a b := fun a b =>
    Subtype.ext (Subtype.ext (commute_of_mem_centG hyreg (Subgroup.mem_subgroupOf.1 a.property)
      (Subgroup.mem_subgroupOf.1 b.property)).eq)
  -- Step 3: descend the mass-`1` Weil measure `mS` on `AS\S` to `AyGy\Gy` and `L.AGx y \ G_y`.
  let AyGy : Subgroup ↥Gy := (L.AGx y).comap eGy.toMonoidHom
  have hAyGy_cl : IsClosed (AyGy : Set ↥Gy) := (L.isClosed_AGx y).preimage eGy.continuous
  have : LocallyCompactSpace ↥AyGy := hAyGy_cl.locallyCompactSpace
  let A1c : TopologicalSpace.PositiveCompacts ↥(L.AGx y) :=
    ⟨⟨(L.AGxOne y : Set _), L.isCompact_AGxOne y⟩,
      ⟨1, mem_interior_iff_mem_nhds.2 ((L.isOpen_AGxOne y).mem_nhds (L.AGxOne y).one_mem)⟩⟩
  let μAy : Measure ↥(L.AGx y) := Measure.haarMeasure A1c
  have : μAy.IsHaarMeasure := inferInstance
  have hAy1 : μAy (L.AGxOne y : Set _) = 1 := Measure.haarMeasure_self
  let eAy := ayGyEquiv (L := L) hGyGx
  let μAyGy : Measure ↥AyGy := μAy.map eAy.symm
  have : μAyGy.IsHaarMeasure :=
    eAy.symm.toMulEquiv.isHaarMeasure_map μAy eAy.symm.continuous eAy.continuous
  have : μAyGy.IsMulRightInvariant :=
    isMulRightInvariant_of_forall_commute (fun a b => Subtype.ext (hGy_comm a.val b.val).eq) μAyGy
  obtain ⟨mS, hmSW, hmS1⟩ := exists_isWeilMeasure_as_mass_one hxss hAMF hL' hyreg hGyGx hc₁ hc₂
    hμ₁ hμ₂ hm'W hm'1
  have hcentS : ∀ (k : ↥(d.kerCentProd hx)) (u : ↥S),
      HS.comapIncl AyGy k * u = u * HS.comapIncl AyGy k := fun k u =>
    Subtype.ext (Subgroup.mem_center_iff.1 (d.kerCentProd_le_center hx k.property) u.val).symm
  let ēA := CosetSpace.quotHomeomorphOfSES HS AyGy
  have hmAyGyW : IsWeilMeasure AyGy.subtype ν μAyGy (mS.map ēA) :=
    isWeilMeasure_map_of_isSES_central HS hcentS hAyGy_cl hHS
      (fun sA hsA f hf hfc => integral_agxInS_ses hxss hAMF hyreg hGyGx
        hAy1 hμA'1 sA hsA f hf hfc)
      hmSW ēA (CosetSpace.quotHomeomorphOfSES_mk HS AyGy)
  have hιGy : ∀ a : ↥AyGy, (L.AGx y).subtype (eAy a) = eGy (AyGy.subtype a) := fun _ => rfl
  let ēGy := CosetSpace.mapHomeomorph AyGy.subtype (L.AGx y).subtype eAy.toMulEquiv eGy hιGy
  have hmap_Ay : μAyGy.map eAy = μAy := by
    rw [Measure.map_map (f := (eAy.symm : _ → _)) (g := (eAy : _ → _))
      eAy.continuous.measurable eAy.symm.continuous.measurable]
    convert Measure.map_id
    funext a; exact eAy.apply_symm_apply a
  have hmGyW : IsWeilMeasure (L.AGx y).subtype (ν.map eGy) μAy ((mS.map ēA).map ēGy) := by
    rw [← hmap_Ay]; exact hmAyGyW.map eAy eGy hιGy
  have hmass : ((mS.map ēA).map ēGy) Set.univ = 1 := by
    rw [Measure.map_apply ēGy.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.map_apply ēA.continuous.measurable MeasurableSet.univ, Set.preimage_univ, hmS1]
  -- Step 4: uniqueness of `d_c`-measures identifies `ν.map eGy = L.dcMeasure y`.
  have hν_dc : L.IsDcMeasure y (ν.map eGy) :=
    ⟨eGy.toMulEquiv.isHaarMeasure_map ν eGy.continuous eGy.symm.continuous, μAy,
      (mS.map ēA).map ēGy, inferInstance, hAy1, hmGyW, hmass⟩
  have hν_eq : L.dcMeasure y = ν.map eGy := L.dcMeasure_eq hyreg hν_dc
  have hν_symm : (L.dcMeasure y).map eGy.symm = ν := by
    rw [hν_eq, Measure.map_map (f := (eGy : _ → _)) (g := (eGy.symm : _ → _))
      eGy.symm.continuous.measurable eGy.continuous.measurable]
    convert Measure.map_id
    funext z; exact eGy.symm_apply_apply z
  rw [hν_symm]
  exact hHS σ hσ ψ hψ hψc

/-- **Centralizer `d_c`-measure comparison with constant `1`** for any `L : d.ReducedLeviDatum`
with `L.AMF = L'.AMF.map (fixEmbed hx)`. -/
theorem integral_dcMeasure_centProd_of_AMF
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {L' : (d.restrictFix x hx).ReducedLeviDatum} {L : d.ReducedLeviDatum}
    (hAMF : L.AMF = L'.AMF.map (d.fixEmbed hx))
    {g' : ↥(d.restrictFix x hx).G} (hL' : L'.IsMx g')
    {s₁ s₂ : ↥(d.torusOf x)} (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x})
    {μ₁ : Measure ↥(Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x)))}
    {μ₂ : Measure ↥(Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x)))}
    (hμ₁ : d.IsTxCentDcMeasure x s₁ μ₁) (hμ₂ : d.IsTxCentDcMeasure x s₂ μ₂)
    (σ : ↥(d.gyInGx x (d.centProd hx (g', (s₁, s₂)))) →
      ↥((d.gyInGx x (d.centProd hx (g', (s₁, s₂)))).comap (d.centProdCent hx hxss)))
    (hσ : ∀ z, (d.centProdCent hx hxss).subgroupComap
      (d.gyInGx x (d.centProd hx (g', (s₁, s₂)))) (σ z) = z)
    (ψ : ↥((d.gyInGx x (d.centProd hx (g', (s₁, s₂)))).comap (d.centProdCent hx hxss)) → ℝ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∫ u, ψ u ∂(((L'.dcMeasure g').prod (μ₁.prod μ₂)).map (centProdDomSubEquiv hxss hyreg)) =
      ∫ z, ∫ k, ψ (σ z * (d.isSES_centProdCent hx hxss).comapIncl
        (d.gyInGx x (d.centProd hx (g', (s₁, s₂)))) k) ∂(d.kerDc hx)
        ∂((L.dcMeasure (d.centProd hx (g', (s₁, s₂)))).map (gyInGxEquiv hGyGx).symm) := by
  obtain ⟨hc₁, hc₂⟩ := commute_of_mem_txCent hx hyreg
  exact integral_dcMeasure_centProd_core hxss hAMF hL' hyreg hGyGx hc₁ hc₂ hμ₁ hμ₂ σ hσ ψ hψ hψc

/-- **Centralizer `d_c`-measure comparison with constant `1`**: on
`S = centProdCent⁻¹(G_y) ≃ (G'_x)_{g'} × Z_{T_x}(s₁) × Z_{T_x}(s₂)`, the product measure
`d_c t' ⊗ μ₁ ⊗ μ₂` is the extension of `d_c t_y` (`L.dcMeasure y`) by `d_c k` (`kerDc`) with
exact constant `1`. -/
theorem integral_dcMeasure_centProd_eq
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {L' : (d.restrictFix x hx).ReducedLeviDatum}
    {rW : ¬ IsHypPlane (d.QW.comp
      (wtSpan (d.extBW hx L'.toFlagLeviDatum) (Sum.elim L'.wtW 0) 0).subtype)}
    {rV : ¬ IsHypPlane (d.QV.comp
      (wtSpan (d.extBV hx L'.toFlagLeviDatum) (Sum.elim L'.wtV 0) 0).subtype)}
    {g' : ↥(d.restrictFix x hx).G} (hL' : L'.IsMx g')
    {s₁ s₂ : ↥(d.torusOf x)} (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x})
    {μ₁ : Measure ↥(Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x)))}
    {μ₂ : Measure ↥(Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x)))}
    (hμ₁ : d.IsTxCentDcMeasure x s₁ μ₁) (hμ₂ : d.IsTxCentDcMeasure x s₂ μ₂)
    (σ : ↥(d.gyInGx x (d.centProd hx (g', (s₁, s₂)))) →
      ↥((d.gyInGx x (d.centProd hx (g', (s₁, s₂)))).comap (d.centProdCent hx hxss)))
    (hσ : ∀ z, (d.centProdCent hx hxss).subgroupComap
      (d.gyInGx x (d.centProd hx (g', (s₁, s₂)))) (σ z) = z)
    (ψ : ↥((d.gyInGx x (d.centProd hx (g', (s₁, s₂)))).comap (d.centProdCent hx hxss)) → ℝ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    ∫ u, ψ u ∂(((L'.dcMeasure g').prod (μ₁.prod μ₂)).map (centProdDomSubEquiv hxss hyreg)) =
      ∫ z, ∫ k, ψ (σ z * (d.isSES_centProdCent hx hxss).comapIncl
        (d.gyInGx x (d.centProd hx (g', (s₁, s₂)))) k) ∂(d.kerDc hx)
        ∂(((d.extendFix hx L'.toFlagLeviDatum rW rV).dcMeasure
          (d.centProd hx (g', (s₁, s₂)))).map (gyInGxEquiv hGyGx).symm) :=
  integral_dcMeasure_centProd_of_AMF hxss (extendFix_AMF_eq_map (rW := rW) (rV := rV))
    hL' hyreg hGyGx hμ₁ hμ₂ σ hσ ψ hψ hψc

/-- **The orbital quotient map `G'_{g'}\G'_x × (T_x/F^× × T_x/F^×) → G_y\G_x`** induced by
`centProdCent`. -/
def centProdOrbMap (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x}) :
    ((d.restrictFix x hx).CentQuot g' ×
        (d.TorusQuot (d.torusOf x) × d.TorusQuot (d.torusOf x))) →
      CosetSpace (centGIncl hGyGx) := fun p =>
  Quotient.liftOn p.1 (fun h =>
    Quotient.liftOn₂ p.2.1 p.2.2
      (fun t₁ t₂ => CosetSpace.mk (centGIncl hGyGx) (d.centProdCent hx hxss (h, (t₁, t₂))))
      (fun t₁ t₂ t₁' t₂' h1 h2 => by
        change QuotientGroup.leftRel (d.scalarsIn (d.torusOf x)) t₁ t₁' at h1
        change QuotientGroup.leftRel (d.scalarsIn (d.torusOf x)) t₂ t₂' at h2
        rw [QuotientGroup.leftRel_apply] at h1 h2
        refine (CosetSpace.mk_eq_mk_iff _ _ _).2 ((CosetSpace.rel_iff _ _ _).2 ?_)
        have hc1 : t₁⁻¹ * t₁' ∈ Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x)) :=
          d.scalarsIn_le_txCent x s₁ h1
        have hc2 : t₂⁻¹ * t₂' ∈ Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x)) :=
          d.scalarsIn_le_txCent x s₂ h2
        have hmem : d.centProd hx (1, (t₁⁻¹ * t₁', t₂⁻¹ * t₂')) ∈
            d.centG (d.centProd hx (g', (s₁, s₂))) := by
          have hp : Commute ((1 : ↥(d.restrictFix x hx).G), (t₁⁻¹ * t₁', t₂⁻¹ * t₂'))
              (g', (s₁, s₂)) :=
            Prod.ext (Commute.one_left g')
              (Prod.ext (Subgroup.mem_centralizer_singleton_iff.1 hc1)
                (Subgroup.mem_centralizer_singleton_iff.1 hc2))
          exact Subgroup.mem_centralizer_singleton_iff.2 (hp.map (d.centProd hx)).eq
        refine ⟨⟨d.centProd hx (1, (t₁⁻¹ * t₁', t₂⁻¹ * t₂')), hmem⟩, Subtype.ext ?_⟩
        change d.centProd hx (h, (t₁', t₂')) =
          d.centProd hx (1, (t₁⁻¹ * t₁', t₂⁻¹ * t₂')) * d.centProd hx (h, (t₁, t₂))
        rw [← map_mul]
        congr 1
        refine Prod.ext (one_mul h).symm (Prod.ext ?_ ?_)
        · have hcom := Subgroup.mem_center_iff.1 (d.scalarsIn_le_center (d.torusOf x) h1) t₁
          change t₁' = (t₁⁻¹ * t₁') * t₁
          rw [← hcom, mul_inv_cancel_left]
        · have hcom := Subgroup.mem_center_iff.1 (d.scalarsIn_le_center (d.torusOf x) h2) t₂
          change t₂' = (t₂⁻¹ * t₂') * t₂
          rw [← hcom, mul_inv_cancel_left]))
    (fun h h' hh => by
      obtain ⟨c, rfl⟩ := (CosetSpace.rel_iff _ _ _).1 hh
      induction p.2.1 using QuotientGroup.induction_on with
      | H t₁ =>
        induction p.2.2 using QuotientGroup.induction_on with
        | H t₂ =>
          refine (CosetSpace.mk_eq_mk_iff _ _ _).2 ((CosetSpace.rel_iff _ _ _).2 ?_)
          have hmem : d.centProd hx (c.val, (1, 1)) ∈ d.centG (d.centProd hx (g', (s₁, s₂))) := by
            have hp : Commute (c.val, (1 : ↥(d.torusOf x) × ↥(d.torusOf x))) (g', (s₁, s₂)) :=
              Prod.ext (Subgroup.mem_centralizer_singleton_iff.1 c.property) (Commute.one_left _)
            exact Subgroup.mem_centralizer_singleton_iff.2 (hp.map (d.centProd hx)).eq
          refine ⟨⟨d.centProd hx (c.val, (1, 1)), hmem⟩, Subtype.ext ?_⟩
          change d.centProd hx (c.val * h, (t₁, t₂)) =
            d.centProd hx (c.val, (1, 1)) * d.centProd hx (h, (t₁, t₂))
          rw [← map_mul]
          congr 1
          exact Prod.ext rfl (Prod.ext (one_mul t₁).symm (one_mul t₂).symm))

@[simp] theorem centProdOrbMap_mk
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x})
    (h : ↥(d.restrictFix x hx).G) (t₁ t₂ : ↥(d.torusOf x)) :
    d.centProdOrbMap hx hxss hGyGx
        (CosetSpace.mk ((d.restrictFix x hx).centG g').subtype h,
          (QuotientGroup.mk t₁, QuotientGroup.mk t₂)) =
      CosetSpace.mk (centGIncl hGyGx) (d.centProdCent hx hxss (h, (t₁, t₂))) := rfl

theorem continuous_centProdOrbMap
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x}) :
    Continuous (d.centProdOrbMap hx hxss hGyGx) := by
  have hq : IsOpenQuotientMap (Prod.map (CosetSpace.mk ((d.restrictFix x hx).centG g').subtype)
      (Prod.map (QuotientGroup.mk (s := d.scalarsIn (d.torusOf x)))
        (QuotientGroup.mk (s := d.scalarsIn (d.torusOf x))))) :=
    (CosetSpace.isOpenQuotientMap_mk _).prodMap
      ((QuotientGroup.isOpenQuotientMap_mk (N := d.scalarsIn (d.torusOf x))).prodMap
        (QuotientGroup.isOpenQuotientMap_mk (N := d.scalarsIn (d.torusOf x))))
  refine hq.continuous_comp_iff.1 ?_
  have hcomp : d.centProdOrbMap hx hxss hGyGx ∘
      Prod.map (CosetSpace.mk ((d.restrictFix x hx).centG g').subtype)
        (Prod.map (QuotientGroup.mk (s := d.scalarsIn (d.torusOf x)))
          (QuotientGroup.mk (s := d.scalarsIn (d.torusOf x)))) =
      CosetSpace.mk (centGIncl hGyGx) ∘ d.centProdCent hx hxss := by
    funext ⟨h, t₁, t₂⟩; rfl
  rw [hcomp]
  exact (CosetSpace.continuous_mk _).comp ((d.continuous_centProd hx).subtype_mk _)

/-- **Orbital quotient homeomorphism**
`G'_{g'}\G'_x × (Z_{T_x}(s₁)\T_x × Z_{T_x}(s₂)\T_x) ≃ₜ G_y\G_x` at a regular read point
`y = centProd (g', s₁, s₂)`. -/
def centProdOrbHomeomorph
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x}) :
    ((d.restrictFix x hx).CentQuot g' ×
        (CosetSpace (Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x))).subtype ×
          CosetSpace (Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x))).subtype)) ≃ₜ
      CosetSpace (centGIncl hGyGx) :=
  let H := d.isSES_centProdCent hx hxss
  let Gy := d.gyInGx x (d.centProd hx (g', (s₁, s₂)))
  let S := Gy.comap (d.centProdCent hx hxss)
  let e12 := CosetSpace.prodHomeomorph (Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x))).subtype
    (Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x))).subtype
  let eAll := CosetSpace.prodHomeomorph ((d.restrictFix x hx).centG g').subtype
    ((Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x))).subtype.prodMap
      (Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x))).subtype)
  let eS_dom := CosetSpace.mapHomeomorph _ S.subtype (centProdDomSubEquiv hxss hyreg).toMulEquiv
    (ContinuousMulEquiv.refl _) (fun _ => rfl)
  let ēG := CosetSpace.quotHomeomorphOfSES H Gy
  let ēIncl := CosetSpace.mapHomeomorph Gy.subtype (centGIncl hGyGx) (gyInGxEquiv hGyGx).toMulEquiv
    (ContinuousMulEquiv.refl _) (fun _ => rfl)
  (((Homeomorph.refl _).prodCongr e12).trans eAll).trans ((eS_dom.trans ēG).trans ēIncl)

theorem centProdOrbHomeomorph_comp_eq
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x}) :
    (centProdOrbHomeomorph hxss hyreg hGyGx : _ → _) ∘
        Prod.map id (Prod.map (d.txQuotToCentQuot x s₁) (d.txQuotToCentQuot x s₂)) =
      d.centProdOrbMap hx hxss hGyGx := by
  funext ⟨q', q₁, q₂⟩
  induction q' using CosetSpace.ind with
  | h h =>
    induction q₁ using QuotientGroup.induction_on with
    | H t₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H t₂ =>
        dsimp only [centProdOrbHomeomorph, Homeomorph.trans_apply, Function.comp_apply,
          Prod.map_apply, id_eq]
        rw [Homeomorph.coe_prodCongr, Prod.map_apply, Homeomorph.refl_apply, id_eq,
          txQuotToCentQuot_mk, txQuotToCentQuot_mk, CosetSpace.prodHomeomorph_mk,
          CosetSpace.prodHomeomorph_mk]
        rfl

/-- Helper: transfer product Weil measures on `G'_{g'}\G'_x × (Z_{T_x}(s₁)\T_x × Z_{T_x}(s₂)\T_x)`
along `centProdOrbMap` to `G_y\G_x`, collapsing each `Measure.map` step in turn. -/
private theorem isWeilMeasure_centProdOrbMap
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {g' : ↥(d.restrictFix x hx).G} {s₁ s₂ : ↥(d.torusOf x)}
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x})
    {μ' : Measure ↥((d.restrictFix x hx).centG g')} [μ'.IsHaarMeasure] [μ'.IsMulRightInvariant]
    {μ₁ : Measure ↥(Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x)))}
    [μ₁.IsHaarMeasure] [μ₁.IsMulRightInvariant]
    {μ₂ : Measure ↥(Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x)))}
    [μ₂.IsHaarMeasure] [μ₂.IsMulRightInvariant]
    {νy : Measure ↥(d.centG (d.centProd hx (g', (s₁, s₂))))}
    [νy.IsHaarMeasure] [νy.IsMulRightInvariant]
    {m' : Measure ((d.restrictFix x hx).CentQuot g')}
    (hm' : IsWeilMeasure ((d.restrictFix x hx).centG g').subtype Measure.haar μ' m')
    (hm₁ : IsWeilMeasure (Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x))).subtype
      Measure.haar μ₁ ((d.txQuotMeasure x).map (d.txQuotToCentQuot x s₁)))
    (hm₂ : IsWeilMeasure (Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x))).subtype
      Measure.haar μ₂ ((d.txQuotMeasure x).map (d.txQuotToCentQuot x s₂)))
    (hSES : ∀ σ : ↥(d.gyInGx x (d.centProd hx (g', (s₁, s₂)))) →
        ↥((d.gyInGx x (d.centProd hx (g', (s₁, s₂)))).comap (d.centProdCent hx hxss)),
      (∀ z, (d.centProdCent hx hxss).subgroupComap
        (d.gyInGx x (d.centProd hx (g', (s₁, s₂)))) (σ z) = z) →
      ∀ ψ : ↥((d.gyInGx x (d.centProd hx (g', (s₁, s₂)))).comap (d.centProdCent hx hxss)) → ℝ,
        Continuous ψ → HasCompactSupport ψ →
        ∫ u, ψ u ∂((μ'.prod (μ₁.prod μ₂)).map (centProdDomSubEquiv hxss hyreg)) =
          ∫ z, ∫ k, ψ (σ z * (d.isSES_centProdCent hx hxss).comapIncl
            (d.gyInGx x (d.centProd hx (g', (s₁, s₂)))) k) ∂(d.kerDc hx)
            ∂(νy.map (gyInGxEquiv hGyGx).symm)) :
    IsWeilMeasure (centGIncl hGyGx) (d.gxFactorMeasure hx hxss) νy
      ((m'.prod ((d.txQuotMeasure x).prod (d.txQuotMeasure x))).map
        (d.centProdOrbMap hx hxss hGyGx)) := by
  let y := d.centProd hx (g', (s₁, s₂))
  let H := d.isSES_centProdCent hx hxss
  let Gy := d.gyInGx x y
  let S := Gy.comap (d.centProdCent hx hxss)
  let eGy := gyInGxEquiv hGyGx
  let eS := centProdDomSubEquiv hxss hyreg
  let T₁ := Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x))
  let T₂ := Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x))
  have := locallyCompactSpace_txCent d x s₁
  have := locallyCompactSpace_txCent d x s₂
  have : (d.gxFactorMeasure hx hxss).IsMulRightInvariant :=
    d.isMulRightInvariant_gxFactorMeasure hx hxss
  have : LocallyCompactSpace ((d.restrictFix x hx).CentQuot g') :=
    (CosetSpace.isOpenQuotientMap_mk _).locallyCompactSpace
  have : SecondCountableTopology ((d.restrictFix x hx).CentQuot g') :=
    (CosetSpace.isOpenQuotientMap_mk _).secondCountableTopology
  have : IsFiniteMeasureOnCompacts m' :=
    hm'.isFiniteMeasureOnCompacts continuous_subtypeVal
      ((d.restrictFix x hx).isClosedEmbedding_centG g')
  have : SigmaFinite m' := inferInstance
  have : SecondCountableTopology (d.TorusQuot (d.torusOf x)) :=
    (QuotientGroup.isOpenQuotientMap_mk (N := d.scalarsIn (d.torusOf x))).secondCountableTopology
  have : LocallyCompactSpace (d.TorusQuot (d.torusOf x)) :=
    (QuotientGroup.isOpenQuotientMap_mk (N := d.scalarsIn (d.torusOf x))).locallyCompactSpace
  have : SigmaFinite (d.txQuotMeasure x) := inferInstance
  -- Step 1: product of the two `T_x` Weil measures, collapsed to a single `.map`.
  let e12 := CosetSpace.prodHomeomorph T₁.subtype T₂.subtype
  have hm12W := isWeilMeasure_prod (Set.isClosed_centralizer {s₁}).isClosedEmbedding_subtypeVal
    (Set.isClosed_centralizer {s₂}).isClosedEmbedding_subtypeVal hm₁ hm₂ e12
    (CosetSpace.prodHomeomorph_mk _ _)
  let f12 := e12 ∘ Prod.map (d.txQuotToCentQuot x s₁) (d.txQuotToCentQuot x s₂)
  have hf12 : Measurable f12 := e12.continuous.measurable.comp
    ((d.continuous_txQuotToCentQuot x s₁).measurable.prodMap
      (d.continuous_txQuotToCentQuot x s₂).measurable)
  have h12 : (((d.txQuotMeasure x).map (d.txQuotToCentQuot x s₁)).prod
        ((d.txQuotMeasure x).map (d.txQuotToCentQuot x s₂))).map e12 =
      ((d.txQuotMeasure x).prod (d.txQuotMeasure x)).map f12 := by
    rw [Measure.map_prod_map _ _ (d.continuous_txQuotToCentQuot x s₁).measurable
        (d.continuous_txQuotToCentQuot x s₂).measurable,
      Measure.map_map e12.continuous.measurable
        ((d.continuous_txQuotToCentQuot x s₁).measurable.prodMap
          (d.continuous_txQuotToCentQuot x s₂).measurable)]
  rw [h12] at hm12W
  -- Step 2: product with `G'_{g'}\G'_x`, collapsed to a single `.map`.
  -- Avoids `synthInstance` timeout on subgroup subtypes under `Prod.instMeasurableMul`.
  have : MeasurableMul ↥((d.restrictFix x hx).centG g') := ContinuousMul.measurableMul
  have : MeasurableMul ↥T₁ := ContinuousMul.measurableMul
  have : MeasurableMul ↥T₂ := ContinuousMul.measurableMul
  have : (μ₁.prod μ₂).IsMulRightInvariant := Measure.prod.instIsMulRightInvariant
  let eAll := CosetSpace.prodHomeomorph ((d.restrictFix x hx).centG g').subtype
    (T₁.subtype.prodMap T₂.subtype)
  have hmAllW := isWeilMeasure_prod ((d.restrictFix x hx).isClosedEmbedding_centG g')
    ((Set.isClosed_centralizer {s₁}).isClosedEmbedding_subtypeVal.prodMap
      (Set.isClosed_centralizer {s₂}).isClosedEmbedding_subtypeVal)
    hm' hm12W eAll (CosetSpace.prodHomeomorph_mk _ _)
  let μProd := m'.prod ((d.txQuotMeasure x).prod (d.txQuotMeasure x))
  let fAll := eAll ∘ Prod.map id f12
  have hfAll : Measurable fAll := eAll.continuous.measurable.comp (measurable_id.prodMap hf12)
  have hAll : (m'.prod (((d.txQuotMeasure x).prod (d.txQuotMeasure x)).map f12)).map eAll =
      μProd.map fAll := by
    have hprod : m'.prod (((d.txQuotMeasure x).prod (d.txQuotMeasure x)).map f12) =
        μProd.map (Prod.map id f12) := by
      conv_lhs => rw [← Measure.map_id (μ := m')]
      exact Measure.map_prod_map _ _ measurable_id hf12
    rw [hprod, Measure.map_map eAll.continuous.measurable (measurable_id.prodMap hf12)]
  rw [hAll] at hmAllW
  -- Step 3: transport to `S \ CentProdDom`, collapsed to a single `.map`.
  have hιS : ∀ p, S.subtype (eS p) =
      (((d.restrictFix x hx).centG g').subtype.prodMap (T₁.subtype.prodMap T₂.subtype)) p :=
    fun _ => rfl
  let eS_dom := CosetSpace.mapHomeomorph
    (((d.restrictFix x hx).centG g').subtype.prodMap (T₁.subtype.prodMap T₂.subtype))
    S.subtype eS.toMulEquiv (ContinuousMulEquiv.refl _) hιS
  have : (μ'.prod (μ₁.prod μ₂)).IsMulRightInvariant := Measure.prod.instIsMulRightInvariant
  have hmSW := hmAllW.map eS (ContinuousMulEquiv.refl _) hιS
  rw [show (⇑(ContinuousMulEquiv.refl (d.CentProdDom hx)) : _ → _) = id from rfl,
    Measure.map_id, Measure.map_map eS_dom.continuous.measurable hfAll] at hmSW
  -- Step 4: descend along `centProdCent` to `Gy \ G_x`, collapsed to a single `.map`.
  have hcent : ∀ (k : ↥(d.kerCentProd hx)) (p : d.CentProdDom hx),
      (d.kerCentProd hx).subtype k * p = p * (d.kerCentProd hx).subtype k := fun k p =>
    (Subgroup.mem_center_iff.1 (d.kerCentProd_le_center hx k.property) p).symm
  have : (νy.map eGy.symm).IsMulRightInvariant := by
    have hcomm : ∀ a b : ↥Gy, Commute a b := fun a b =>
      Subtype.ext (Subtype.ext (commute_of_mem_centG hyreg (Subgroup.mem_subgroupOf.1 a.property)
        (Subgroup.mem_subgroupOf.1 b.property)).eq)
    have : (νy.map eGy.symm).IsHaarMeasure :=
      eGy.symm.toMulEquiv.isHaarMeasure_map νy eGy.symm.continuous eGy.continuous
    exact isMulRightInvariant_of_forall_commute hcomm _
  let ēG := CosetSpace.quotHomeomorphOfSES H Gy
  have hmGyW := isWeilMeasure_map_of_isSES_central H hcent (d.isClosed_gyInGx x y)
    (fun s hs φ hφ hφc => (d.isGxFactorMeasure_gxFactorMeasure hx hxss).integral_eq s hs φ hφ hφc)
    hSES hmSW ēG (CosetSpace.quotHomeomorphOfSES_mk H Gy)
  rw [Measure.map_map ēG.continuous.measurable (eS_dom.continuous.measurable.comp hfAll)] at hmGyW
  -- Step 5: transport to `CosetSpace (centGIncl hGyGx)` and match `centProdOrbMap`.
  have hιIncl : ∀ z : ↥Gy, centGIncl hGyGx (eGy z) = (ContinuousMulEquiv.refl _) (Gy.subtype z) :=
    fun _ => rfl
  let ēIncl := CosetSpace.mapHomeomorph Gy.subtype (centGIncl hGyGx) eGy.toMulEquiv
    (ContinuousMulEquiv.refl _) hιIncl
  have hmap_Gy : (νy.map eGy.symm).map eGy = νy := by
    rw [Measure.map_map (f := (eGy.symm : _ → _)) (g := (eGy : _ → _))
      eGy.continuous.measurable eGy.symm.continuous.measurable]
    convert Measure.map_id
    funext z; exact eGy.apply_symm_apply z
  have hmFinalW := hmGyW.map eGy (ContinuousMulEquiv.refl _) hιIncl
  rw [show (⇑(ContinuousMulEquiv.refl ↥(Subgroup.centralizer {d.diag x})) : _ → _) = id from rfl,
    Measure.map_id, hmap_Gy, Measure.map_map ēIncl.continuous.measurable
      (ēG.continuous.measurable.comp (eS_dom.continuous.measurable.comp hfAll))] at hmFinalW
  have heq_map : (ēIncl : _ → _) ∘ (ēG ∘ (eS_dom ∘ fAll)) = d.centProdOrbMap hx hxss hGyGx := by
    funext ⟨q', q₁, q₂⟩
    induction q' using CosetSpace.ind with
    | h h =>
      induction q₁ using QuotientGroup.induction_on with
      | H t₁ =>
        induction q₂ using QuotientGroup.induction_on with
        | H t₂ =>
          dsimp only [fAll, f12, e12, eAll, eS_dom, ēG, ēIncl, T₁, T₂, Prod.map_apply, id_eq,
            Function.comp_apply]
          rw [txQuotToCentQuot_mk, txQuotToCentQuot_mk, CosetSpace.prodHomeomorph_mk,
            CosetSpace.prodHomeomorph_mk]
          rfl
  rwa [heq_map] at hmFinalW

/-- Combine `exists_isTxCentDcMeasure` and `isWeilMeasure_map_txQuotMeasure` for a single `s`. -/
private theorem exists_isTxCentDcMeasure_weil
    {s : ↥(d.torusOf x)} (hs : s ∈ d.txEllRegSet x)
    (hc : ∀ a b : ↥(d.torusOf x), Commute a s → Commute b s → Commute a b) :
    ∃ μ : Measure ↥(Subgroup.centralizer ({s} : Set ↥(d.torusOf x))),
      d.IsTxCentDcMeasure x s μ ∧
      IsWeilMeasure (Subgroup.centralizer ({s} : Set ↥(d.torusOf x))).subtype Measure.haar μ
        ((d.txQuotMeasure x).map (d.txQuotToCentQuot x s)) := by
  have := locallyCompactSpace_txCent d x s
  have : SecondCountableTopology ↥(Subgroup.centralizer ({s} : Set ↥(d.torusOf x))) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : MeasurableMul ↥(Subgroup.centralizer ({s} : Set ↥(d.torusOf x))) :=
    ContinuousMul.measurableMul
  obtain ⟨μ, hμ⟩ := exists_isTxCentDcMeasure hs hc
  have : μ.IsHaarMeasure := hμ.1
  have := isMulRightInvariant_txCent hc μ
  exact ⟨μ, hμ, isWeilMeasure_map_txQuotMeasure hc hμ⟩

/-- Helper core for `gxOrbQuot_gxFactorMeasure_of_AMF` taking commutativity of `Z_{T_x}(sᵢ)`
explicitly. -/
private theorem gxOrbQuot_gxFactorMeasure_core
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {L' : (d.restrictFix x hx).ReducedLeviDatum} {L : d.ReducedLeviDatum}
    (hAMF : L.AMF = L'.AMF.map (d.fixEmbed hx))
    {g' : ↥(d.restrictFix x hx).G} (hL' : L'.IsMx g')
    {s₁ s₂ : ↥(d.torusOf x)} (hs₁ : s₁ ∈ d.txEllRegSet x) (hs₂ : s₂ ∈ d.txEllRegSet x)
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hL : L.IsMx (d.centProd hx (g', (s₁, s₂))))
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x})
    (hc₁ : ∀ a b : ↥(d.torusOf x), Commute a s₁ → Commute b s₁ → Commute a b)
    (hc₂ : ∀ a b : ↥(d.torusOf x), Commute a s₂ → Commute b s₂ → Commute a b) :
    gxOrbQuot (d.gxFactorMeasure hx hxss) hGyGx (L.dcMeasure (d.centProd hx (g', (s₁, s₂)))) =
      (((d.restrictFix x hx).orbQuotMeasure g' (L'.dcMeasure g')).prod
        ((d.txQuotMeasure x).prod (d.txQuotMeasure x))).map
          (d.centProdOrbMap hx hxss hGyGx) := by
  let y := d.centProd hx (g', (s₁, s₂))
  have := d.locallyCompactSpace_centG y
  have := (d.restrictFix x hx).locallyCompactSpace_centG g'
  have : LocallyCompactSpace ↥(Subgroup.centralizer {d.diag x}) :=
    (Set.isClosed_centralizer _).locallyCompactSpace
  -- Local `SecondCountableTopology` and `MeasurableMul` avoid `synthInstance` backtracking on
  -- subgroup subtypes of `G` and `torusOf`.
  have : SecondCountableTopology ↥(Subgroup.centralizer {d.diag x}) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology ↥(d.centG y) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology ↥((d.restrictFix x hx).centG g') :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology ↥(Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x))) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology ↥(Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x))) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : MeasurableMul ↥(d.centG y) := ContinuousMul.measurableMul
  have : MeasurableMul ↥((d.restrictFix x hx).centG g') := ContinuousMul.measurableMul
  have : MeasurableMul ↥(Subgroup.centralizer {d.diag x}) := ContinuousMul.measurableMul
  have : MeasurableMul ↥(Subgroup.centralizer ({s₁} : Set ↥(d.torusOf x))) :=
    ContinuousMul.measurableMul
  have : MeasurableMul ↥(Subgroup.centralizer ({s₂} : Set ↥(d.torusOf x))) :=
    ContinuousMul.measurableMul
  obtain ⟨μ₁, hμ₁, hm₁⟩ := exists_isTxCentDcMeasure_weil hs₁ hc₁
  obtain ⟨μ₂, hμ₂, hm₂⟩ := exists_isTxCentDcMeasure_weil hs₂ hc₂
  have : μ₁.IsHaarMeasure := hμ₁.1
  have : μ₂.IsHaarMeasure := hμ₂.1
  have := isMulRightInvariant_txCent hc₁ μ₁
  have := isMulRightInvariant_txCent hc₂ μ₂
  have hdc' : L'.IsDcMeasure g' (L'.dcMeasure g') :=
    ReducedLeviDatum.isDcMeasure_dcMeasure hL'.exists_isDcMeasure
  have : (L'.dcMeasure g').IsHaarMeasure := hdc'.1
  have : (L'.dcMeasure g').IsMulRightInvariant :=
    isMulRightInvariant_of_mem_regularSet hL'.regular _
  have hdc : L.IsDcMeasure y (L.dcMeasure y) :=
    ReducedLeviDatum.isDcMeasure_dcMeasure hL.exists_isDcMeasure
  have : (L.dcMeasure y).IsHaarMeasure := hdc.1
  have : (L.dcMeasure y).IsMulRightInvariant := isMulRightInvariant_of_mem_regularSet hyreg _
  have : (d.gxFactorMeasure hx hxss).IsMulRightInvariant :=
    d.isMulRightInvariant_gxFactorMeasure hx hxss
  have hm' := (d.restrictFix x hx).orbQuotMeasure_spec (x := g') (L'.dcMeasure g')
  have hgx := gxOrbQuot_spec (d.gxFactorMeasure hx hxss) hGyGx (L.dcMeasure y)
  have hmFinalW := isWeilMeasure_centProdOrbMap hxss hyreg hGyGx hm' hm₁ hm₂
    (fun σ hσ ψ hψ hψc => integral_dcMeasure_centProd_core hxss hAMF hL' hyreg hGyGx hc₁ hc₂
      hμ₁ hμ₂ σ hσ ψ hψ hψc)
  exact IsWeilMeasure.unique (continuous_centGIncl hGyGx) (isClosedEmbedding_centGIncl hGyGx)
    hgx hmFinalW

/-- **Comparison of orbital quotient measures with constant `1`** for any `L : d.ReducedLeviDatum`
with `L.AMF = L'.AMF.map (fixEmbed hx)` and `L.IsMx (centProd (g', s₁, s₂))`. -/
theorem gxOrbQuot_gxFactorMeasure_of_AMF
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {L' : (d.restrictFix x hx).ReducedLeviDatum} {L : d.ReducedLeviDatum}
    (hAMF : L.AMF = L'.AMF.map (d.fixEmbed hx))
    {g' : ↥(d.restrictFix x hx).G} (hL' : L'.IsMx g')
    {s₁ s₂ : ↥(d.torusOf x)} (hs₁ : s₁ ∈ d.txEllRegSet x) (hs₂ : s₂ ∈ d.txEllRegSet x)
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hL : L.IsMx (d.centProd hx (g', (s₁, s₂))))
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x}) :
    gxOrbQuot (d.gxFactorMeasure hx hxss) hGyGx (L.dcMeasure (d.centProd hx (g', (s₁, s₂)))) =
      (((d.restrictFix x hx).orbQuotMeasure g' (L'.dcMeasure g')).prod
        ((d.txQuotMeasure x).prod (d.txQuotMeasure x))).map
          (d.centProdOrbMap hx hxss hGyGx) := by
  obtain ⟨hc₁, hc₂⟩ := commute_of_mem_txCent hx hyreg
  exact gxOrbQuot_gxFactorMeasure_core hxss hAMF hL' hs₁ hs₂ hyreg hL hGyGx hc₁ hc₂

/-- **Comparison of orbital quotient measures with constant `1`**: at a regular read point
`y = centProd (g', s₁, s₂)`, the Weil quotient measure
`gxOrbQuot (gxFactorMeasure) hGyGx (L.dcMeasure y)` on `G_y\G_x` equals the pushforward of
`d'.orbQuotMeasure g' (L'.dcMeasure g') ⊗ txQuotMeasure ⊗ txQuotMeasure` along
`centProdOrbMap`.  The constant is `1` because `gxFactorMeasure` is by definition
`dg' ⊗ dt₁ ⊗ dt₂ / d_c k`, with the same `Measure.haar` as in `thetaF` and `txQuotMeasure`; it is
not Beuzart-Plessis' measure defined through the exponential map. -/
theorem gxOrbQuot_gxFactorMeasure_eq
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {L' : (d.restrictFix x hx).ReducedLeviDatum}
    {rW : ¬ IsHypPlane (d.QW.comp
      (wtSpan (d.extBW hx L'.toFlagLeviDatum) (Sum.elim L'.wtW 0) 0).subtype)}
    {rV : ¬ IsHypPlane (d.QV.comp
      (wtSpan (d.extBV hx L'.toFlagLeviDatum) (Sum.elim L'.wtV 0) 0).subtype)}
    {g' : ↥(d.restrictFix x hx).G} (hL' : L'.IsMx g')
    {s₁ s₂ : ↥(d.torusOf x)} (hs₁ : s₁ ∈ d.txEllRegSet x) (hs₂ : s₂ ∈ d.txEllRegSet x)
    (hyreg : d.centProd hx (g', (s₁, s₂)) ∈ regularSet d.G d.lie)
    (hGyGx : d.centG (d.centProd hx (g', (s₁, s₂))) ≤ Subgroup.centralizer {d.diag x}) :
    gxOrbQuot (d.gxFactorMeasure hx hxss) hGyGx
        ((d.extendFix hx L'.toFlagLeviDatum rW rV).dcMeasure (d.centProd hx (g', (s₁, s₂)))) =
      (((d.restrictFix x hx).orbQuotMeasure g' (L'.dcMeasure g')).prod
        ((d.txQuotMeasure x).prod (d.txQuotMeasure x))).map
          (d.centProdOrbMap hx hxss hGyGx) :=
  gxOrbQuot_gxFactorMeasure_of_AMF hxss (extendFix_AMF_eq_map (rW := rW) (rV := rV))
    hL' hs₁ hs₂ hyreg (isMx_extendFix hx hxss hL' hs₁ hs₂ hyreg) hGyGx

end MeasureComparison

end GGPData

end GSpinGGP
