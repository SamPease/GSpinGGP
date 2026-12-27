/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.TxLocalChartAudit
import GSpinGGP.TraceFormula.TxExpDomain

/-!
# Sanity checks for `IsTxExpDomain` (`TraceFormula/TxExpDomain.lean`)

* `exists_isTxExpDomain_one`: the structure is satisfiable at `x = 1`, for every `W`, with
  `0 ∈ ω''` and `1 ∈ Ω''`.  Here `T_1 = F^×` and `𝔱_1 = F · 1`, and the sets are written down
  directly: `Ω'' = C = {c : |c - 1| < r₀}` and `ω'' = U_C · 1` with `exp : U_C ≃ C`.  The proof uses
  no assumption from the literature.
* `exists_isTxExpDomain_split4`: the structure is satisfiable, together with `IsDiagProductDomain`
  and `IsDiagScalarDomain`, in a case where `T_x` is not commutative: `W = F⁴` split and
  `P(x₀) = -1`, so `T_{x₀} = GSpin(W)` (`torusOf_eq_top_split4`) and `𝔱_{x₀} = gspin(W)`
  (`lieTx_negX`).  The instance is not a degenerate one: `ω''` contains `0` and an element that is
  not a scalar, and `Ω''` contains `x₀` but not `-x₀`.  It is obtained from
  `exists_isDiagProductDomain_isTxExpDomain`, so it depends on the axiom `waldspurger_goodNbhd`.
-/

noncomputable section

open CliffordAlgebra Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace Sanity

variable {F : Type} [NontriviallyNormedField F] [LocalField F]

open GGPData

/-- `𝔱_{x₀} = gspin(W)`. -/
theorem lieTx_negX : (split4Data (F := F)).lieTx negX = gspin (split4Data (F := F)).QW := by
  refine le_antisymm (fun X hX => (mem_lieTx.mp hX).1) fun X hX => mem_lieTx.mpr ⟨hX, ?_, ?_⟩
  · exact (commute_negX_of_mem_evenOdd hX.1).symm.eq
  · intro w hw
    rw [fixedSub_negX, Submodule.mem_bot] at hw
    rw [hw, map_zero]

/-- `e₀ e₂` is not a scalar in `C(F⁴)`: `[e₀ e₂, e₁] = −e₂`. -/
theorem mul_e0_e2_ne_algebraMap (c : F) :
    ι (split4Data (F := F)).QW (Pi.single 0 1) * ι (split4Data (F := F)).QW (Pi.single 2 1) ≠
      algebraMap F (CliffordAlgebra (split4Data (F := F)).QW) c := by
  let Q := (split4Data (F := F)).QW
  intro hc
  have hcomm : ι Q (Pi.single 0 1) * ι Q (Pi.single 2 1) * ι Q (Pi.single 1 1) =
      ι Q (Pi.single 1 1) * (ι Q (Pi.single 0 1) * ι Q (Pi.single 2 1)) := by
    rw [hc]; exact Algebra.commutes c _
  have h21 : ι Q (Pi.single 2 1) * ι Q (Pi.single 1 1) =
      -(ι Q (Pi.single 1 1) * ι Q (Pi.single 2 1)) := by
    rw [ι_mul_ι_comm, show QuadraticMap.polar Q (Pi.single 2 1) (Pi.single 1 1) = 0 by
      rw [show Q = split4Form from rfl, polar_split4Form]; simp, map_zero, zero_sub]
  have h01 : ι Q (Pi.single 0 1) * ι Q (Pi.single 1 1) =
      1 - ι Q (Pi.single 1 1) * ι Q (Pi.single 0 1) := by
    rw [ι_mul_ι_comm, show QuadraticMap.polar Q (Pi.single 0 1) (Pi.single 1 1) = 1 by
      rw [show Q = split4Form from rfl, polar_split4Form]; simp, map_one]
  rw [mul_assoc, h21, mul_neg, ← mul_assoc, h01, sub_mul, one_mul, neg_sub, mul_assoc,
    sub_eq_self] at hcomm
  have h := congrFun (ι_injective Q (hcomm.trans (map_zero (ι Q)).symm)) 2
  simp at h

/-- `𝔱_{x₀}` contains `e₀ e₂`, which is not a scalar (`mul_e0_e2_ne_algebraMap`). -/
theorem exists_mem_lieTx_negX_not_scalar :
    ∃ Y ∈ (split4Data (F := F)).lieTx negX,
      ∀ c : F, Y ≠ algebraMap F (CliffordAlgebra (split4Data (F := F)).QW) c :=
  ⟨_, by rw [lieTx_negX]; exact ι_mul_ι_mem_gspin _ _ _, mul_e0_e2_ne_algebraMap⟩

variable [IsUltrametricDist F]

/-! ## The case `x = 1` -/

/-- The exponential on small balls of `F`: arbitrarily small compact open `U ∋ 0` and a subgroup
`C = {c : |c - 1| < r₀}` such that `exp : U → C` is bijective, continuous and additive, and `U` is
stable under translation by its elements. -/
private theorem exists_scalar_exp {V : Set F} (hV : V ∈ 𝓝 (0 : F)) :
    ∃ (C : Subgroup Fˣ) (U : Set F), U ⊆ V ∧ IsOpen U ∧ IsCompact U ∧ (0 : F) ∈ U ∧
      ContinuousOn (expA F : F → F) U ∧ Set.InjOn (expA F : F → F) U ∧
      (∀ c ∈ C, ∃ r ∈ U, (c : F) = expA F r) ∧
      (∀ r ∈ U, ∃ c ∈ C, (c : F) = expA F r) ∧
      ∀ r ∈ U, ∀ s : F, (s + r ∈ U ↔ s ∈ U) ∧ (s ∈ U → expA F (s + r) = expA F s * expA F r) := by
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨Uc, hUc, -, hcont⟩ := exists_nhds_continuousOn_expA F (A := F)
  obtain ⟨Ua, hUa, hadd⟩ := expA_add_of_commute F (A := F)
  obtain ⟨ρ, hρ, hB⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hV hUc) (inter_mem hUa
    (eventually_eq_zero_of_expA_eq_one F (A := F))))
  have hBadd : ∀ r ∈ Metric.ball (0 : F) ρ, ∀ s ∈ Metric.ball (0 : F) ρ,
      s + r ∈ Metric.ball (0 : F) ρ ∧ s - r ∈ Metric.ball (0 : F) ρ := fun r hr s hs => by
    rw [mem_ball_zero_iff] at *
    exact ⟨(IsUltrametricDist.norm_add_le_max s r).trans_lt (max_lt hs hr),
      mem_ball_zero_iff.2 ((IsUltrametricDist.norm_sub_le_max s r).trans_lt (max_lt hs hr))⟩
  have hexp : ∀ r ∈ Metric.ball (0 : F) ρ, ∀ s ∈ Metric.ball (0 : F) ρ,
      expA F (s + r) = expA F s * expA F r := fun r hr s hs =>
    hadd s (hB hs).2.1 r (hB hr).2.1 (Commute.all s r)
  obtain ⟨log, hlogc, hlog1, hlog⟩ := exists_logA F (A := F)
  obtain ⟨r₁, hr₁, hlogB⟩ := Metric.mem_nhds_iff.1 (inter_mem (hlogc.preimage_mem_nhds
    (by rw [hlog1]; exact Metric.ball_mem_nhds 0 hρ)) hlog)
  have hr₀ : 0 < min r₁ 1 := lt_min hr₁ one_pos
  let C : Subgroup Fˣ := TauCeti.unitsBallSubgroup F hr₀ (min_le_right _ _)
  have hC : ∀ a : F, a ∈ Metric.ball (1 : F) (min r₁ 1) ↔ ∃ c ∈ C, (c : F) = a := fun a => by
    constructor
    · intro ha
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [mem_ball_iff_norm, zero_sub, norm_neg, norm_one] at ha
        exact (ha.trans_le (min_le_right _ _)).false
      exact ⟨Units.mk0 a ha0, mem_ball_iff_norm.1 ha, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact mem_ball_iff_norm.2 hc
  let U : Set F := Metric.ball 0 ρ ∩ expA F ⁻¹' Metric.ball 1 (min r₁ 1)
  have hcB : ContinuousOn (expA F : F → F) (Metric.ball 0 ρ) := hcont.mono fun r hr => (hB hr).1.2
  have hUcl : IsClosed U := hcB.preimage_isClosed_of_isClosed (IsUltrametricDist.isClosed_ball 0 ρ)
    (IsUltrametricDist.isClosed_ball 1 _)
  refine ⟨C, U, fun r hr => (hB hr.1).1.1, hcB.isOpen_inter_preimage Metric.isOpen_ball
    Metric.isOpen_ball, (isCompact_closedBall (0 : F) ρ).of_isClosed_subset hUcl fun r hr =>
      Metric.ball_subset_closedBall hr.1, ⟨Metric.mem_ball_self hρ, ?_⟩,
    hcB.mono Set.inter_subset_left, ?_, fun c hc => ?_,
    fun r hr => (hC _).1 hr.2, fun r hr s => ⟨?_, fun hs => hexp r hr.1 s hs.1⟩⟩
  · rw [Set.mem_preimage, expA_zero_eq_one]
    exact Metric.mem_ball_self hr₀
  · intro s hs r hr hsr
    have h := hexp r hr.1 _ (hBadd r hr.1 s hs.1).2
    rw [sub_add_cancel, hsr] at h
    obtain ⟨c, -, hc⟩ := (hC _).1 hr.2
    exact sub_eq_zero.1 ((hB (hBadd r hr.1 s hs.1).2).2.2
      (mul_right_cancel₀ (hc ▸ c.ne_zero) (h.symm.trans (one_mul _).symm)))
  · have hc' : (c : F) ∈ Metric.ball (1 : F) (min r₁ 1) := (hC _).2 ⟨c, hc, rfl⟩
    have h := hlogB (Metric.ball_subset_ball (min_le_left _ _) hc')
    have h2 : expA F (log c) = c := h.2
    exact ⟨log c, ⟨h.1, by rwa [Set.mem_preimage, h2]⟩, h2.symm⟩
  · obtain ⟨c, hcC, hc⟩ := (hC _).1 hr.2
    constructor
    · rintro ⟨hs, hs'⟩
      have hsB : s ∈ Metric.ball (0 : F) ρ := by simpa using (hBadd r hr.1 _ hs).2
      obtain ⟨c', hcC', hc'⟩ := (hC _).1 hs'
      refine ⟨hsB, (hC _).2 ⟨c' * c⁻¹, C.mul_mem hcC' (C.inv_mem hcC), ?_⟩⟩
      rw [Units.val_mul, hc', hexp r hr.1 s hsB, ← hc, Units.mul_inv_cancel_right]
    · rintro ⟨hs, hs'⟩
      obtain ⟨c', hcC', hc'⟩ := (hC _).1 hs'
      refine ⟨(hBadd r hr.1 s hs).1, (hC _).2 ⟨c' * c, C.mul_mem hcC' hcC, ?_⟩⟩
      rw [Units.val_mul, hc', hc, hexp r hr.1 s hs]

omit [IsUltrametricDist F] in
/-- `𝔱_1 = F · 1`. -/
theorem mem_lieTx_one_iff (d : GGPData F) {Y : CliffordAlgebra d.QW} :
    Y ∈ d.lieTx 1 ↔ ∃ r : F, Y = algebraMap F _ r := by
  refine ⟨fun hY => eq_algebraMap_of_adV_eq_zero d.nondeg (mem_lieTx.mp hY).1
    (LinearMap.ext fun w => (mem_lieTx.mp hY).2.2 w (by simp)), ?_⟩
  rintro ⟨r, rfl⟩
  exact d.algebraMap_mem_lieTx r

/-- `IsTxExpDomain` holds at `x = 1` for arbitrarily small `ω''`, with `0 ∈ ω''` and `1 ∈ Ω''`. -/
theorem exists_isTxExpDomain_one (d : GGPData F) {ω₀ : Set (CliffordAlgebra d.QW)}
    (hω₀ : ω₀ ∈ 𝓝 0) :
    ∃ C Ω'' ω'' U_C, d.IsTxExpDomain 1 ω₀ C Ω'' ω'' U_C ∧ 0 ∈ ω'' ∧ 1 ∈ Ω'' := by
  have := isTopologicalRing_of_moduleTopology F (CliffordAlgebra d.QW)
  have : ContinuousSMul F (CliffordAlgebra d.QW) := IsModuleTopology.toContinuousSMul F _
  let α : F → CliffordAlgebra d.QW := algebraMap F (CliffordAlgebra d.QW)
  have hα : Continuous α := continuous_algebraMap F _
  have hαinj : Function.Injective α := (algebraMap F (CliffordAlgebra d.QW)).injective
  obtain ⟨C, U, hUV, hUo, hUcpt, h0, hcU, hinj, hlog, hexpC, hadd⟩ := exists_scalar_exp (F := F)
    (inter_mem (hα.continuousAt.preimage_mem_nhds (by rwa [show α 0 = 0 from map_zero _]))
      (eventually_expA_algebraMap F (A := CliffordAlgebra d.QW)))
  have hexpα : ∀ r ∈ U, expA F (α r) = α (expA F r) := fun r hr => (hUV hr).2
  -- a linear retraction `C(W) → F` of `r ↦ r · 1`
  obtain ⟨lam, hlam⟩ := (Algebra.linearMap F (CliffordAlgebra d.QW)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hαinj)
  have hlamα : ∀ r, lam (α r) = r := fun r => LinearMap.congr_fun hlam r
  have hlamc : Continuous lam := IsModuleTopology.continuous_of_linearMap lam
  have hset : (Subtype.val ⁻¹' (α '' U) : Set ↥(d.lieTx 1)) = (fun Y => lam Y.val) ⁻¹' U := by
    ext ⟨Y, hY⟩
    obtain ⟨r, rfl⟩ := (mem_lieTx_one_iff d).1 hY
    change α r ∈ α '' U ↔ lam (α r) ∈ U
    rw [hαinj.mem_set_image, hlamα]
  have hconj : ∀ (s : ↥(d.torusOf 1)) (r : F), d.torusConj 1 s (α r) = α r := fun s r => by
    change (d.txU s : CliffordAlgebra d.QW) * algebraMap F _ r *
      (((d.txU s)⁻¹ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = _
    rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
  let Ω'' : Set ↥(d.torusOf 1) := d.txScalar 1 '' C
  -- `e^{r · 1} = c` for `c = e^r ∈ C`
  have hte : ∀ r ∈ U, ∀ c : Fˣ, (c : F) = expA F r → d.IsTxExp 1 (d.txScalar 1 c) (α r) :=
    fun r hr c hc => by
    change algebraMap F (CliffordAlgebra d.QW) c = 1 * expA F (α r)
    rw [one_mul, hexpα r hr, hc]
  have hex : ∀ Y : ↥(α '' U), ∃ t : ↥Ω'', d.IsTxExp 1 t.val Y.val := by
    rintro ⟨_, r, hr, rfl⟩
    obtain ⟨c, hcC, hc⟩ := hexpC r hr
    exact ⟨⟨_, c, hcC, rfl⟩, hte r hr c hc⟩
  choose φ hφ using hex
  have hφc : Continuous φ := by
    have hemb : IsEmbedding fun t : ↥Ω'' => (d.txU t.val : CliffordAlgebra d.QW) :=
      (isEmbedding_units_val F).comp
        (IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal))
    have h1 : Continuous fun Y : ↥(α '' U) => α (expA F (lam Y.val)) :=
      hα.comp (hcU.comp_continuous (hlamc.comp continuous_subtypeVal) (by
        rintro ⟨_, r, hr, rfl⟩
        change lam (α r) ∈ U
        rwa [hlamα]))
    refine hemb.continuous_iff.2 (h1.congr ?_)
    rintro ⟨_, r, hr, rfl⟩
    rw [hlamα, ← hexpα r hr, ← one_mul (expA F (α r))]
    exact (hφ ⟨α r, r, hr, rfl⟩).symm
  have hφb : Function.Bijective φ := by
    constructor
    · rintro ⟨_, r, hr, rfl⟩ ⟨_, s, hs, rfl⟩ h
      have h1 := hφ ⟨α r, r, hr, rfl⟩
      rw [h] at h1
      have h2 : (1 : CliffordAlgebra d.QW) * expA F (α r) = 1 * expA F (α s) :=
        h1.symm.trans (hφ ⟨α s, s, hs, rfl⟩)
      rw [one_mul, one_mul, hexpα r hr, hexpα s hs] at h2
      exact Subtype.ext (congrArg α (hinj hr hs (hαinj h2)))
    · rintro ⟨_, c, hcC, rfl⟩
      obtain ⟨r, hr, hc⟩ := hlog c hcC
      exact ⟨⟨α r, r, hr, rfl⟩, Subtype.ext ((hφ ⟨α r, r, hr, rfl⟩).eq (hte r hr c hc))⟩
  have hωcpt : IsCompact (α '' U) := hUcpt.image hα
  have : CompactSpace ↥(α '' U) := isCompact_iff_compactSpace.1 hωcpt
  have := t2Space_of_moduleTopology F (CliffordAlgebra d.QW)
  let e : ↥(α '' U) ≃ₜ ↥Ω'' := hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφb)
  have : CompactSpace ↥Ω'' := e.compactSpace
  refine ⟨C, Ω'', α '' U, U, ⟨⟨hset ▸ hUo.preimage (hlamc.comp continuous_subtypeVal),
    hset ▸ hUcpt.isClosed.preimage (hlamc.comp continuous_subtypeVal), ?_, ?_⟩, ?_, ⟨e, hφ⟩,
    ⟨Ω'', subset_rfl, isCompact_iff_compactSpace.2 this, fun t ht => ⟨1, t, ht, by simp⟩⟩,
    hUo.mem_nhds h0, hlog, hexpC, fun r hr Y => ?_, ?_⟩, ⟨0, h0, map_zero _⟩,
    ⟨1, C.one_mem, map_one _⟩⟩
  · rintro s _ ⟨r, hr, rfl⟩
    rw [hconj]
    exact ⟨r, hr, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨1, α r, (hUV hr).1, (hconj 1 r).symm⟩
  · rintro _ ⟨r, -, rfl⟩
    exact d.algebraMap_mem_lieTx r
  · constructor
    · rintro ⟨s, hs, hsY⟩
      refine ⟨s - r, ((hadd r hr _).1).1 (by rwa [sub_add_cancel]), ?_⟩
      change algebraMap F _ (s - r) = Y
      rw [map_sub, sub_eq_iff_eq_add]
      exact hsY
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s + r, ((hadd r hr s).1).2 hs, map_add _ _ _⟩
  · rintro r hr _ ⟨s, hs, rfl⟩
    have h1 : α s + algebraMap F _ r = α (s + r) := (map_add _ _ _).symm
    rw [h1, hexpα _ (((hadd r hr s).1).2 hs), (hadd r hr s).2 hs, hexpα s hs]
    exact map_mul _ _ _

/-! ## The case `P(x) = -1` -/

/-- `IsTxExpDomain` holds at `x₀` for arbitrarily small `ω''`, with a compatible product good
domain; `ω''` is not contained in the scalars, and `Ω''` is not stable under `-1`. -/
theorem exists_isTxExpDomain_split4 {ω₀ : Set (CliffordAlgebra (split4Data (F := F)).QW)}
    (hω₀ : ω₀ ∈ 𝓝 0) :
    ∃ C Ω' Ω'' ω'' U_C,
      (split4Data (F := F)).IsDiagProductDomain isNondeg_fixedSub_negX Set.univ Set.univ Set.univ
        Ω' Ω'' ∧
      (split4Data (F := F)).IsDiagScalarDomain isNondeg_fixedSub_negX C Ω' Ω'' ∧
      (split4Data (F := F)).IsTxExpDomain negX ω₀ C Ω'' ω'' U_C ∧
      0 ∈ ω'' ∧
      (∃ Y ∈ ω'', ∀ c : F, Y ≠ algebraMap F (CliffordAlgebra (split4Data (F := F)).QW) c) ∧
      (⟨negX, (split4Data (F := F)).self_mem_torusOf negX⟩ : ↥((split4Data (F := F)).torusOf negX))
        ∈ Ω'' ∧
      (split4Data (F := F)).txScalar negX (-1) *
        ⟨negX, (split4Data (F := F)).self_mem_torusOf negX⟩ ∉ Ω'' := by
  let d := split4Data (F := F)
  obtain ⟨C, Ω', Ω'', ω'', U_C, hP, -, hC, -, hE, h0, -⟩ :=
    d.exists_isDiagProductDomain_isTxExpDomain isNondeg_fixedSub_negX isSS_negX univ_mem univ_mem
      univ_mem hω₀ (ω_t := Set.univ) univ_mem fun _ _ _ => Set.mem_univ _
  refine ⟨C, Ω', Ω'', ω'', U_C, hP, hC, hE, h0, ?_, hP.self_mem_right,
    fun h => hC.neg_one_notMem (hC.mem_of_txScalar_mul_mem_right _ _ hP.self_mem_right h)⟩
  -- a small multiple of a non-scalar element of `𝔱_{x₀}`
  obtain ⟨Y, hY, hYc⟩ := exists_mem_lieTx_negX_not_scalar (F := F)
  have : ContinuousSMul F (CliffordAlgebra d.QW) := IsModuleTopology.toContinuousSMul F _
  have hc : Continuous fun r : F => (⟨r • Y, (d.lieTx negX).smul_mem r hY⟩ : ↥(d.lieTx negX)) :=
    (continuous_id.smul continuous_const).subtype_mk _
  have hev : ∀ᶠ r in 𝓝 (0 : F), r • Y ∈ ω'' :=
    hc.continuousAt.preimage_mem_nhds (hE.isTxNbhd.isOpen.mem_nhds
      (by change (0 : F) • Y ∈ ω''; rwa [zero_smul]))
  obtain ⟨r, hr, hr0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : F)}ᶜ))).exists
  refine ⟨r • Y, hr, fun c hc => hYc (r⁻¹ * c) ?_⟩
  rw [map_mul, ← hc, ← Algebra.smul_def, inv_smul_smul₀ hr0]

end Sanity

end GSpinGGP
