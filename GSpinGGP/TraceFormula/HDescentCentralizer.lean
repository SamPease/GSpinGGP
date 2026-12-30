/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.WeilStages
import GSpinGGP.TraceFormula.DescentLift
import GSpinGGP.TraceFormula.HDescentApply

/-!
# Semisimple descent of `J` through `G_x`

Let `x ∈ GSpin(W)(F)` be semisimple, `G_x = Z_G(diag x)`, `Ḡ_x̄` the image of `G_x(F)` in
`Ḡ = G(F)/A_G(F)` and `H̄_x̄` that of `H_x(F)` in `H̄ = H(F)/A_{G,H}(F)`.  `distribJ_eq_descent`
writes `J(f)` as an integral over `H̄\Ḡ` and `H̄_x̄\H̄` of the function

  `I_f(u) = ∫_{H̄_x̄} 1_Ω(y) η^H_x(y) f(u⁻¹ y u) ξ(y) dy`   (`descentInner`)

on `Ḡ`.  This file proves the steps of Beuzart-Plessis, Astérisque 418, (11.6.3), pp. 251–252, that
pass from there to `Ḡ_x̄\Ḡ` and `H̄_x̄\Ḡ_x̄` (Thesis, proof of Prop 12.3.1):

* `I_f` is left invariant under `H̄_x̄` (`descentInner_mul_left`);
* if `I_f` is integrable on `H̄_x̄\Ḡ`, then
  `J(f) = |C_x|⁻¹ ∫_{Ḡ_x̄\Ḡ} ∫_{H̄_x̄\Ḡ_x̄} I_f(k g) dk dg` (`distribJ_eq_descent_centralizer`).

The integrability of `I_f` for functions that descend to `Ω_x` is in `HDescentLift.lean`.

The definitions and formulas are the same for `F = ℝ` and `F = ℂ`, with `Ω_x` open and completely
`G_x(F)`-invariant and `f` a Schwartz function.  They are given for `F` ultrametric because
`G(F)/A_G(F)`, `H̄_x̄` and `distribJ_eq_descent` are.
-/

noncomputable section

open MeasureTheory Topology Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

/-! ### The group `Ḡ_x̄(F)` -/

section Group

variable (d : GGPData F) (x : ↥(GSpin d.QW))

/-- `Ḡ_x̄(F)`: the image of `G_x(F) = Z_G(diag x)(F)` in `G(F)/A_G(F)`. -/
abbrev GxbSub : Subgroup d.GmodAG :=
  (Subgroup.centralizer {d.diag x}).map (QuotientGroup.mk' d.AG)

/-- The inclusion `H̄_x̄(F) → G(F)/A_G(F)`. -/
abbrev hxbToGbar : ↥(d.HxbSub x) →* d.GmodAG := d.toGmodAG.comp (d.HxbSub x).subtype

theorem hxbToGbar_mem (h : ↥(d.HxbSub x)) : d.hxbToGbar x h ∈ d.GxbSub x := by
  obtain ⟨_, y, hy, rfl⟩ := h
  exact ⟨y, d.coe_mem_centralizer hy, rfl⟩

/-- The inclusion `H̄_x̄(F) → Ḡ_x̄(F)`. -/
abbrev hxbToGxb : ↥(d.HxbSub x) →* ↥(d.GxbSub x) :=
  (d.hxbToGbar x).codRestrict _ (d.hxbToGbar_mem x)

theorem comap_mk_GxbSub :
    (d.GxbSub x).comap (QuotientGroup.mk' d.AG) = Subgroup.centralizer {d.diag x} := by
  refine Subgroup.comap_map_eq_self ?_
  rw [QuotientGroup.ker_mk']
  exact d.AG_le_center.trans (Subgroup.center_le_centralizer _)

/-- `Ḡ_x̄(F)` is closed in `G(F)/A_G(F)`. -/
theorem isClosed_GxbSub : IsClosed (d.GxbSub x : Set d.GmodAG) :=
  isClosed_map_mk' (d.AG_le_center.trans (Subgroup.center_le_centralizer _))
    (Set.isClosed_centralizer _)

instance locallyCompactSpace_GxbSub : LocallyCompactSpace ↥(d.GxbSub x) :=
  (d.isClosed_GxbSub x).isClosedEmbedding_subtypeVal.locallyCompactSpace

theorem isClosedEmbedding_hxbToGbar : IsClosedEmbedding (d.hxbToGbar x) :=
  d.isClosedEmbedding_toGmodAG.comp isClosed_HxbSub.isClosedEmbedding_subtypeVal

theorem isClosedEmbedding_hxbToGxb : IsClosedEmbedding (d.hxbToGxb x) :=
  (IsClosedEmbedding.of_comp_iff
    (d.isClosed_GxbSub x).isClosedEmbedding_subtypeVal).1 (d.isClosedEmbedding_hxbToGbar x)

variable {d x} in
/-- **`Ḡ_x̄(F)` is unimodular** for `x` semisimple: a quotient of the unimodular group `G_x(F)`
(`isMulRightInvariant_haar_centralizer_diag`) by the closed central subgroup `A_G(F)`. -/
theorem isMulRightInvariant_haar_GxbSub
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    (Measure.haar : Measure ↥(d.GxbSub x)).IsMulRightInvariant := by
  have hS : ∀ (S : Subgroup ↥d.G) [LocallyCompactSpace ↥S],
      S = Subgroup.centralizer {d.diag x} →
        (Measure.haar : Measure ↥S).IsMulRightInvariant := by
    rintro _ _ rfl; exact isMulRightInvariant_haar_centralizer_diag hss
  have hcl : IsClosed ((d.GxbSub x).comap (QuotientGroup.mk' d.AG) : Set ↥d.G) := by
    rw [comap_mk_GxbSub]; exact Set.isClosed_centralizer _
  have := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have := hS _ (d.comap_mk_GxbSub x)
  have H := (TopologicalGroup.IsSES.ofClosedSubgroup d.AG d.isClosed_AG).comap
    (d.isClosed_GxbSub x)
  refine Measure.isMulRightInvariant_of_modularCharacter_eq_one_of_regular Measure.haar fun g => ?_
  obtain ⟨b, rfl⟩ := H.isOpenQuotientMap.surjective g
  rw [← H.modularCharacter_eq_of_commute (b := b) fun a => Subtype.ext
    (Subgroup.mem_center_iff.1 (d.AG_le_center a.2) b).symm]
  exact DFunLike.congr_fun (Measure.modularCharacter_eq_one_of_isMulRightInvariant Measure.haar) b

variable {d x} in
/-- Every Haar measure of `H̄_x̄(F)` is right invariant, for `x` semisimple. -/
theorem isMulRightInvariant_HxbSub
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (μx : Measure ↥(d.HxbSub x)) [μx.IsHaarMeasure] : μx.IsMulRightInvariant :=
  have := isMulRightInvariant_haar_HxbSub hss
  isMulRightInvariant_of_haar μx

variable {d x} in
/-- Every Haar measure of `Ḡ_x̄(F)` is right invariant, for `x` semisimple. -/
theorem isMulRightInvariant_GxbSub
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (μG : Measure ↥(d.GxbSub x)) [μG.IsHaarMeasure] : μG.IsMulRightInvariant :=
  have := isMulRightInvariant_haar_GxbSub hss
  isMulRightInvariant_of_haar μG

variable {d x} in
/-- The quotient measures on `Ḡ_x̄(F)\Ḡ(F)` and `H̄_x̄(F)\Ḡ_x̄(F)` exist for `x` semisimple.

Same statement over `ℝ` and `ℂ`; ultrametric `F` here only through the groups and measures. -/
theorem exists_isWeilMeasure_GxbSub
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (μx : Measure ↥(d.HxbSub x)) [μx.IsHaarMeasure]
    (μG : Measure ↥(d.GxbSub x)) [μG.IsHaarMeasure] :
    (∃ m₂ : Measure (CosetSpace (d.GxbSub x).subtype),
      IsWeilMeasure (d.GxbSub x).subtype d.measGmodAG μG m₂) ∧
    (∃ m₃ : Measure (CosetSpace (d.hxbToGxb x)),
      IsWeilMeasure (d.hxbToGxb x) μG μx m₃) := by
  have := isMulRightInvariant_HxbSub hss μx
  have := isMulRightInvariant_GxbSub hss μG
  have h₂ := (d.isClosed_GxbSub x).isClosedEmbedding_subtypeVal
  have h₃ := d.isClosedEmbedding_hxbToGxb x
  exact ⟨(weil_quotient (d.GxbSub x).subtype h₂.continuous h₂ _ _).exists,
    (weil_quotient (d.hxbToGxb x) h₃.continuous h₃ _ _).exists⟩

end Group

/-! ### The inner integral -/

section Inner

variable (d : GGPData F) (x : ↥(GSpin d.QW))

/-- The integrand `1_Ω(h) η^H_x(h) f(g⁻¹ h g) ξ(h)` of the descent of `J` to `H_x`, with
`Ω = A_{G,H}(F) (Ω_x ∩ H(F))`, on `H(F)`. -/
def descentIntegrand (Ωx : Set ↥d.G) (ψ : NontrivialAddChar F) (f : ↥d.G → ℂ) (g : ↥d.G)
    (h : ↥d.H) : ℂ :=
  (d.descentDomainH Ωx).indicator (fun h =>
    (descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit h) : ℂ) * kernelIntegrand d ψ f g h) h

/-- **The inner integral of the descent of `J`** (Beuzart-Plessis, Astérisque 418, (11.6.3), p. 251,
second equality): `I_f(u) = ∫_{H̄_x̄(F)} 1_Ω(y) η^H_x(y) f(u⁻¹ y u) ξ(y) dy`, as a function of
`u ∈ G(F)/A_G(F)`, computed at representatives (`descentInner_mk`). -/
def descentInner (Ωx : Set ↥d.G) (ψ : NontrivialAddChar F) (f : ↥d.G → ℂ)
    (μx : Measure ↥(d.HxbSub x)) (u : d.GmodAG) : ℂ :=
  ∫ y : ↥(d.HxbSub x),
    d.descentIntegrand x Ωx ψ f (Quotient.out u) (Quotient.out (y : d.HmodAGH)) ∂μx

variable {d x} {Ωx : Set ↥d.G} {χ : CentralCharOn d} {ψ : NontrivialAddChar F} {f : ↥d.G → ℂ}

private theorem descentJac_lieHZero_mul_of_mem_AGHinH {a : ↥d.H} (ha : a ∈ d.AGHinH) (h : ↥d.H) :
    descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit (a * h)) =
      descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit h) := by
  obtain ⟨t, ht⟩ := exists_eq_diag_scalar_of_mem_AGH (Subgroup.mem_subgroupOf.1 ha)
  have e : d.hUnit (a * h) =
      ((d.diag (scalarGSpin d.QW t) : ↥d.G) : d.ambientˣ) * d.hUnit h := by
    simp only [hUnit, Subgroup.coe_mul, ht]
  rw [e, descentJac_central_mul d.lieHZero (d.diag_scalarGSpin_commute t)]

theorem descentIntegrand_of_mem {h : ↥d.H} (hh : h ∈ d.descentDomainH Ωx) (g : ↥d.G) :
    d.descentIntegrand x Ωx ψ f g h =
      (descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit h) : ℂ) * kernelIntegrand d ψ f g h :=
  Set.indicator_of_mem hh _

theorem descentIntegrand_of_notMem {h : ↥d.H} (hh : h ∉ d.descentDomainH Ωx) (g : ↥d.G) :
    d.descentIntegrand x Ωx ψ f g h = 0 :=
  Set.indicator_of_notMem hh _

/-- `Ω = A_{G,H}(F) (Ω_x ∩ H(F))` is saturated for `H(F) → H̄(F)`. -/
private theorem mem_descentDomainH_of_mk_eq {h k : ↥d.H}
    (hhk : (QuotientGroup.mk h : d.HmodAGH) = QuotientGroup.mk k)
    (hh : h ∈ d.descentDomainH Ωx) : k ∈ d.descentDomainH Ωx := by
  obtain ⟨a, ha, rfl⟩ := exists_eq_mul_of_mk_eq hhk
  exact mul_mem_descentDomainH (Subgroup.mem_subgroupOf.1 ha) hh

/-- `h ↦ 1_Ω(h) η^H_x(h) f(g⁻¹ h g) ξ(h)` depends only on the class of `h` modulo `A_{G,H}(F)`. -/
theorem descentIntegrand_eq_of_mk_eq (hf : IsChiEquivariant d χ f) (g : ↥d.G) {h k : ↥d.H}
    (hhk : (QuotientGroup.mk h : d.HmodAGH) = QuotientGroup.mk k) :
    d.descentIntegrand x Ωx ψ f g h = d.descentIntegrand x Ωx ψ f g k := by
  have hmem : k ∈ d.descentDomainH Ωx ↔ h ∈ d.descentDomainH Ωx :=
    ⟨mem_descentDomainH_of_mk_eq hhk.symm, mem_descentDomainH_of_mk_eq hhk⟩
  obtain ⟨a, ha, rfl⟩ := exists_eq_mul_of_mk_eq hhk
  by_cases hh : h ∈ d.descentDomainH Ωx
  · rw [descentIntegrand_of_mem hh, descentIntegrand_of_mem (hmem.2 hh),
      descentJac_lieHZero_mul_of_mem_AGHinH ha, kernelIntegrand_mul_AGH d χ ψ f hf g a h ha]
  · rw [descentIntegrand_of_notMem hh, descentIntegrand_of_notMem (hmem.not.2 hh)]

/-- `g ↦ f(g⁻¹ h g) ξ(h)` depends only on the class of `g` modulo the central subgroup
`A_G(F)`. -/
theorem descentIntegrand_eq_of_mk_eq_left {g g' : ↥d.G}
    (hg : (QuotientGroup.mk g : d.GmodAG) = QuotientGroup.mk g') (h : ↥d.H) :
    d.descentIntegrand x Ωx ψ f g h = d.descentIntegrand x Ωx ψ f g' h := by
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ d.AG, g' = g * a := ⟨g⁻¹ * g', QuotientGroup.eq.1 hg, by group⟩
  simp only [descentIntegrand, kernelIntegrand_mul_AG d ψ f g ha]

/-- The integrand of `distribJ_eq_descent` is `descentIntegrand` at representatives. -/
private theorem indicator_eq_descentIntegrand (g : ↥d.G) (y : ↥(d.HxbSub x)) :
    Set.indicator {y : ↥(d.HxbSub x) | ∃ z ∈ d.descentDomainH Ωx,
        (y : d.HmodAGH) = QuotientGroup.mk z}
      (fun y => (descentJac d.lieHZero (d.hUnit (d.diagH x))
          (d.hUnit (Quotient.out (y : d.HmodAGH))) : ℂ) *
        kernelIntegrand d ψ f g (Quotient.out (y : d.HmodAGH))) y =
      d.descentIntegrand x Ωx ψ f g (Quotient.out (y : d.HmodAGH)) := by
  by_cases hy : Quotient.out (y : d.HmodAGH) ∈ d.descentDomainH Ωx
  · rw [descentIntegrand_of_mem hy, Set.indicator_of_mem]
    exact ⟨_, hy, (QuotientGroup.out_eq' _).symm⟩
  · rw [descentIntegrand_of_notMem hy, Set.indicator_of_notMem]
    rintro ⟨z, hz, e⟩
    exact hy (mem_descentDomainH_of_mk_eq (e.symm.trans (QuotientGroup.out_eq' _).symm) hz)

/-- `I_f` at the class of `g`. -/
theorem descentInner_mk (μx : Measure ↥(d.HxbSub x)) (g : ↥d.G) :
    d.descentInner x Ωx ψ f μx (QuotientGroup.mk g) =
      ∫ y : ↥(d.HxbSub x), d.descentIntegrand x Ωx ψ f g (Quotient.out (y : d.HmodAGH)) ∂μx :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ =>
    descentIntegrand_eq_of_mk_eq_left (QuotientGroup.out_eq' _) _)

/-- `I_{c f} = c I_f`.  Same statement over `ℝ` and `ℂ`; ultrametric `F` here only through
`descentInner`. -/
theorem descentInner_smul (c : ℂ) (f : ↥d.G → ℂ) (μx : Measure ↥(d.HxbSub x)) (u : d.GmodAG) :
    d.descentInner x Ωx ψ (c • f) μx u = c * d.descentInner x Ωx ψ f μx u := by
  rw [descentInner, descentInner, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  beta_reduce
  by_cases hy : Quotient.out (y : d.HmodAGH) ∈ d.descentDomainH Ωx
  · rw [descentIntegrand_of_mem hy, descentIntegrand_of_mem hy, kernelIntegrand_smul, mul_left_comm]
  · rw [descentIntegrand_of_notMem hy, descentIntegrand_of_notMem hy, mul_zero]

/-- The integrand at `k g`, `k ∈ H_x(F)`, is the integrand at `g`, conjugated by `k`. -/
private theorem descentIntegrand_mul_left (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx)
    {k : ↥d.H} (hk : k ∈ d.HxSub x) (g : ↥d.G) (h : ↥d.H) :
    d.descentIntegrand x Ωx ψ f ((k : ↥d.G) * g) h =
      d.descentIntegrand x Ωx ψ f g (k⁻¹ * h * k) := by
  have hconj : ∀ {k : ↥d.H}, k ∈ d.HxSub x → ∀ {h : ↥d.H}, h ∈ d.descentDomainH Ωx →
      k * h * k⁻¹ ∈ d.descentDomainH Ωx := by
    rintro k hk h ⟨c, hc, z, ⟨hz, hzH⟩, e⟩
    refine ⟨c, hc, k * z * (k : ↥d.G)⁻¹, ⟨hΩ.conj_mem k (mem_HxSub_iff.1 hk) z hz,
      d.H.mul_mem (d.H.mul_mem k.2 hzH) (d.H.inv_mem k.2)⟩, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, e, ← mul_assoc (k : ↥d.G),
      Subgroup.mem_center_iff.1 (d.AGH_le_center hc) k]
    simp only [mul_assoc]
  have hmem : k⁻¹ * h * k ∈ d.descentDomainH Ωx ↔ h ∈ d.descentDomainH Ωx :=
    ⟨fun H => by simpa [mul_assoc] using hconj hk H,
      fun H => by simpa using hconj ((d.HxSub x).inv_mem hk) H⟩
  have hη : descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit (k⁻¹ * h * k)) =
      descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit h) :=
    descentJac_conj d.lieHZero (x := d.hUnit (d.diagH x)) (g := d.hUnit k⁻¹)
      (d.conjAd_mem_lieHZero k⁻¹) (d.conjAd_mem_lieHZero k)
      (congrArg (fun u : ↥d.G => ((u : d.ambientˣ) : d.ambient))
        (mem_HxSub_iff.1 ((d.HxSub x).inv_mem hk))) (d.hUnit h)
  by_cases hh : h ∈ d.descentDomainH Ωx
  · rw [descentIntegrand_of_mem hh, descentIntegrand_of_mem (hmem.2 hh), hη,
      kernelIntegrand_mul_left]
  · rw [descentIntegrand_of_notMem hh, descentIntegrand_of_notMem (hmem.not.2 hh)]

/-- **`I_f` is left invariant under `H̄_x̄(F)`** (used in Beuzart-Plessis, Astérisque 418, p. 251,
to combine the outer integrals of (11.6.3)): substitute `y ↦ k⁻¹ y k`, with `H̄_x̄(F)`
unimodular. -/
theorem descentInner_mul_left
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx) (hf : IsChiEquivariant d χ f)
    (μx : Measure ↥(d.HxbSub x)) [μx.IsHaarMeasure] (k : ↥(d.HxbSub x)) (u : d.GmodAG) :
    d.descentInner x Ωx ψ f μx (d.hxbToGbar x k * u) = d.descentInner x Ωx ψ f μx u := by
  have := isMulRightInvariant_HxbSub hss μx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨k', rfl⟩ := toHxb_surjective k
  let Φ : ↥(d.HxbSub x) → ℂ := fun y =>
    d.descentIntegrand x Ωx ψ f g (Quotient.out (y : d.HmodAGH))
  have hu : d.hxbToGbar x (d.toHxb x k') * QuotientGroup.mk g =
      QuotientGroup.mk (((k' : ↥d.H) : ↥d.G) * g) := rfl
  rw [hu, descentInner_mk, descentInner_mk]
  calc _ = ∫ y, Φ ((d.toHxb x k')⁻¹ * y * d.toHxb x k') ∂μx :=
        integral_congr_ae (Filter.Eventually.of_forall fun y => by
          refine (descentIntegrand_mul_left hΩ k'.2 g _).trans
            (descentIntegrand_eq_of_mk_eq hf g ?_)
          exact (QuotientGroup.mk_conj_out d.AGHinH _ _).trans (QuotientGroup.out_eq' _).symm)
    _ = ∫ y, Φ (y * d.toHxb x k') ∂μx :=
        integral_mul_left_eq_self (fun y => Φ (y * d.toHxb x k')) (d.toHxb x k')⁻¹
    _ = ∫ y, Φ y ∂μx := integral_mul_right_eq_self Φ _

end Inner

/-! ### The outer integrals -/

section Outer

variable {d : GGPData F} {x : ↥(GSpin d.QW)} {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}

/-- **The descent of `J` with the outer integral over `H̄_x̄(F)\Ḡ(F)`**: the integrals over
`H̄(F)\Ḡ(F)` and `H̄_x̄(F)\H̄(F)` of `distribJ_eq_descent` combine when `I_f` is integrable. -/
theorem distribJ_eq_integral_descentInner (hW : ¬ IsHypPlane d.QW)
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
    (hP : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω')
    (μx : Measure ↥(d.HxbSub x)) [μx.IsHaarMeasure]
    (χ : CentralCharOn d) (ψ : NontrivialAddChar F) {f : ↥d.G → ℂ} (hfc : Continuous f)
    (hfχ : IsChiEquivariant d χ f) (hfs : HasCompactSupportModAG d f)
    (hf : Function.support f ⊆ (d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω''))
    {m₁ : Measure (CosetSpace (d.hxbToGbar x))}
    (hm₁ : IsWeilMeasure (d.hxbToGbar x) d.measGmodAG μx m₁)
    (hint : Integrable (fun p => d.descentInner x (d.centProdSet hx Ω' Ω'') ψ f μx
      (CosetSpace.out (d.hxbToGbar x) p)) m₁) :
    distribJ d ψ f = (Nat.card (d.pmQuot x) : ℂ)⁻¹ *
      ∫ p, d.descentInner x (d.centProdSet hx Ω' Ω'') ψ f μx
        (CosetSpace.out (d.hxbToGbar x) p) ∂m₁ := by
  -- not `isMulRightInvariant_HxbSub`: with it the unification below is much slower
  have := isMulRightInvariant_haar_HxbSub hss
  have := isMulRightInvariant_of_haar μx
  have := d.isMulRightInvariant_haar_HmodAGH
  obtain ⟨m, hm⟩ := exists_isWeilMeasure_HxbSub μx
  rw [distribJ_eq_descent hW hss hp hs hP μx hm χ ψ hfc hfχ hfs hf,
    (integral_cosetSpace_stages_of_invariant isClosed_HxbSub.isClosedEmbedding_subtypeVal
      d.isClosedEmbedding_toGmodAG hm₁ hm d.weilMeasureHG_spec
      (descentInner_mul_left hss hp.isGoodDomain hfχ μx) hint).2.2]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p =>
    integral_congr_ae (Filter.Eventually.of_forall fun q => ?_))
  -- the inner integral at the representative of `[out q] · [out p]`
  have hu : d.toGmodAG (CosetSpace.out (d.HxbSub x).subtype q) *
      CosetSpace.out d.toGmodAG p = QuotientGroup.mk
        (((Quotient.out (CosetSpace.out (d.HxbSub x).subtype q : d.HmodAGH) : ↥d.H) : ↥d.G) *
          Quotient.out (CosetSpace.out d.toGmodAG p : d.GmodAG)) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', ← toGmodAG_mk, QuotientGroup.out_eq']
  beta_reduce
  rw [hu, descentInner_mk]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => indicator_eq_descentIntegrand _ y)

/-- **The descent of `J` through `G_x`** (Beuzart-Plessis, Astérisque 418, (11.6.3), p. 251, third
equality; Thesis, proof of Prop 12.3.1): if `I_f` is integrable on `H̄_x̄(F)\Ḡ(F)`,
`J(f) = |C_x|⁻¹ ∫_{Ḡ_x̄(F)\Ḡ(F)} ∫_{H̄_x̄(F)\Ḡ_x̄(F)} I_f(k g) dk dg`.  Beuzart-Plessis writes it
under the same assumption ("Assume one moment that the exterior double integral above is absolutely
convergent"), which he then proves for the lifts of `𝒮_scusp(Ω_x)`; see
`integrable_descentInner`. -/
theorem distribJ_eq_descent_centralizer (hW : ¬ IsHypPlane d.QW)
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
    (hP : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω')
    (μx : Measure ↥(d.HxbSub x)) [μx.IsHaarMeasure]
    (μG : Measure ↥(d.GxbSub x)) [μG.IsHaarMeasure]
    (χ : CentralCharOn d) (ψ : NontrivialAddChar F) {f : ↥d.G → ℂ} (hfc : Continuous f)
    (hfχ : IsChiEquivariant d χ f) (hfs : HasCompactSupportModAG d f)
    (hf : Function.support f ⊆ (d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω''))
    {m₁ : Measure (CosetSpace (d.hxbToGbar x))}
    (hm₁ : IsWeilMeasure (d.hxbToGbar x) d.measGmodAG μx m₁)
    (hint : Integrable (fun p => d.descentInner x (d.centProdSet hx Ω' Ω'') ψ f μx
      (CosetSpace.out (d.hxbToGbar x) p)) m₁)
    {m₂ : Measure (CosetSpace (d.GxbSub x).subtype)}
    (hm₂ : IsWeilMeasure (d.GxbSub x).subtype d.measGmodAG μG m₂)
    {m₃ : Measure (CosetSpace (d.hxbToGxb x))}
    (hm₃ : IsWeilMeasure (d.hxbToGxb x) μG μx m₃) :
    distribJ d ψ f = (Nat.card (d.pmQuot x) : ℂ)⁻¹ *
      ∫ q, ∫ p, d.descentInner x (d.centProdSet hx Ω' Ω'') ψ f μx
        (((CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x)) : d.GmodAG) *
          CosetSpace.out (d.GxbSub x).subtype q) ∂m₃ ∂m₂ := by
  have := isMulRightInvariant_HxbSub hss μx
  have := isMulRightInvariant_GxbSub hss μG
  rw [distribJ_eq_integral_descentInner hW hss hp hs hP μx χ ψ hfc hfχ hfs hf hm₁ hint]
  congr 1
  exact (integral_cosetSpace_stages_of_invariant (ι := d.hxbToGxb x) (j := (d.GxbSub x).subtype)
    (d.isClosedEmbedding_hxbToGxb x) (d.isClosed_GxbSub x).isClosedEmbedding_subtypeVal
    hm₁ hm₃ hm₂ (descentInner_mul_left hss hp.isGoodDomain hfχ μx) hint).2.2

end Outer

end GGPData

end GSpinGGP
