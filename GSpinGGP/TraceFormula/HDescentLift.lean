/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HDescentCentralizer

/-!
# The inner integral of the descent of `J`, for functions that descend to `Ω_x`

Let `x ∈ GSpin(W)(F)` be semisimple and let `f` descend to a family `(α_i, φ_i)` on the good domain
`Ω_x ⊆ G_x(F)` (`IsDescentLift`; for the `χ`-projection of a lift of Beuzart-Plessis,
Astérisque 418, Prop. 5.7.1(ii), see `isDescentLift_chiProj`).  Put `φ_i' = (η^G_x)^{-1/2} φ_i`
(`descentTwist`).  The function `I_f` on `G(F)/A_G(F)` of `descentInner` then satisfies

  `I_f(k g) = ∑_i α_i(g) I_{φ_i'}(k z_i)`, `k ∈ G_x(F)`

(`descentInner_eq_sum`).  Since `α_i` has compact support on `G_x(F)\G(F)`, `I_f` is integrable on
`H̄_x̄(F)\Ḡ(F)` as soon as every `I_{φ_i'}` is integrable on `H̄_x̄(F)\Ḡ_x̄(F)`
(`integrable_descentInner`), and `J(f)` is
`|C_x|⁻¹ ∑_i (∫_{Ḡ_x̄\Ḡ} α_i) (∫_{H̄_x̄\Ḡ_x̄} I_{φ_i'})` (`distribJ_eq_sum_of_isDescentLift`).
These are the steps of Beuzart-Plessis, Astérisque 418, pp. 251–252, that do not use the product
decomposition of `G_x` (Thesis, proof of Prop 12.3.1).

For the convergence of `I_{φ_i'}(g)`, `g ∈ G_x(F)`, the closed support (`tsupport`) of
`h ↦ φ_i(g⁻¹ h g)` on `H_x(F)` must not meet the boundary of `Ω = A_{G,H}(F) (Ω_x ∩ H(F))`.  This
holds if that closed support lies in the open set `Ω`, as for `φ_i ∈ C_c^∞(Ω_x)` over any local
field, and also if `Ω` is closed in `H_x(F)`, whatever `φ_i` is.  The second case occurs for `F`
ultrametric (`isClosed_descentDomainH`) and is the one used in `distribJ_eq_sum_of_isDescentLift`.
Over `F = ℝ` and `F = ℂ` the domain `Ω_x` is open and completely invariant but not closed, and the
first case applies: a Schwartz function on `Ω_x` (Beuzart-Plessis, §3.1) has its closed support in
`Ω_x`.  What rapid decay replaces there is compactness of the support modulo `A_G(F)`
(`HasCompactSupportModAG`), not the condition at the boundary.
-/

noncomputable section

open MeasureTheory Topology Pointwise
open scoped ENNReal

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]

/-- `(η^G_x)^{-1/2} φ`: the function on `G_x(F)` through which `φ` enters the descent of `J`. -/
def descentTwist (d : GGPData F) (x : ↥(GSpin d.QW)) (φ : ↥d.G → ℂ) (y : ↥d.G) : ℂ :=
  (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ)) : ℂ)⁻¹ * φ y

variable {d : GGPData F} {x : ↥(GSpin d.QW)} {Ωx : Set ↥d.G} {χ : CentralCharOn d}
  {ψ : NontrivialAddChar F} {f φ : ↥d.G → ℂ}

theorem _root_.GSpinGGP.IsChiEquivariant.descentTwist (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) (hφ : IsChiEquivariant d χ φ) :
    IsChiEquivariant d χ (d.descentTwist x φ) := fun a y => by
  rw [GGPData.descentTwist, GGPData.descentTwist, descentJac_lie_mul_of_mem_AG hW hV a.2, hφ]
  ring

omit [IsUltrametricDist F] in
/-- `(η^G_x)^{-1/2} φ` at `g⁻¹ y g`, `g ∈ G_x(F)`. -/
theorem descentTwist_conj {g : ↥d.G} (hg : g ∈ Subgroup.centralizer {d.diag x}) (y : ↥d.G) :
    d.descentTwist x φ (g⁻¹ * y * g) =
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ)) : ℂ)⁻¹ *
        φ (g⁻¹ * y * g) := by
  have := descentJac_lie_conj_of_mem_centralizerModAG
    (d.centralizer_le_centralizerModAG _ (inv_mem hg)) y
  rw [inv_inv] at this
  rw [descentTwist, this]

omit [IsUltrametricDist F] in
/-- `(c φ)' = c φ'` for `φ' = (η^G_x)^{-1/2} φ` (`descentTwist`).  Unified. -/
theorem descentTwist_smul (c : ℂ) (φ : ↥d.G → ℂ) :
    d.descentTwist x (c • φ) = c • d.descentTwist x φ :=
  funext fun _ => mul_left_comm _ _ _

/-! ### The integrand -/

/-- `H_x(F) → H̄_x̄(F)` is an open quotient map (open mapping theorem). -/
private theorem isOpenQuotientMap_toHxb : IsOpenQuotientMap (d.toHxb x) :=
  have : LocallyCompactSpace ↥(d.HxSub x) :=
    (Set.isClosed_centralizer {d.diagH x}).isClosedEmbedding_subtypeVal.locallyCompactSpace
  ⟨toHxb_surjective, continuous_toHxb,
    (d.toHxb x).isOpenMap_of_sigmaCompact toHxb_surjective continuous_toHxb⟩

/-- The integrand of `I_f(g)` at the class of `h ∈ H_x(F)`. -/
private theorem descentIntegrand_out_toHxb (hf : IsChiEquivariant d χ f) (g : ↥d.G)
    (h : ↥(d.HxSub x)) :
    d.descentIntegrand x Ωx ψ f g
        (Quotient.out ((d.toHxb x h : ↥(d.HxbSub x)) : d.HmodAGH)) =
      d.descentIntegrand x Ωx ψ f g h :=
  descentIntegrand_eq_of_mk_eq hf g (QuotientGroup.out_eq' ((d.toHxb x h : ↥(d.HxbSub x)) :
    d.HmodAGH))

/-- The integrand of `I_f` at the classes of `g ∈ G(F)` and `h ∈ H_x(F)`. -/
private theorem descentIntegrand_out_out (hf : IsChiEquivariant d χ f) (g : ↥d.G)
    (h : ↥(d.HxSub x)) :
    d.descentIntegrand x Ωx ψ f (Quotient.out (QuotientGroup.mk g : d.GmodAG))
        (Quotient.out ((d.toHxb x h : ↥(d.HxbSub x)) : d.HmodAGH)) =
      d.descentIntegrand x Ωx ψ f g h :=
  (descentIntegrand_out_toHxb hf _ h).trans
    (descentIntegrand_eq_of_mk_eq_left (QuotientGroup.out_eq' _) _)

/-- The integrand of `I_f(k g)` is `∑_i α_i(g)` times that of `I_{φ_i'}(k z_i)`. -/
theorem descentIntegrand_eq_sum (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx) (hf : IsChiEquivariant d χ f)
    {ι : Type*} [Fintype ι] {α φ : ι → ↥d.G → ℂ} (hφ : ∀ i, IsChiEquivariant d χ (φ i))
    {k g : ↥d.G} {z : ι → ↥d.G} (hk : k ∈ Subgroup.centralizer {d.diag x})
    (hz : ∀ i, z i ∈ Subgroup.centralizer {d.diag x})
    (H : ∀ y ∈ Ωx,
      (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ)) : ℂ) *
        f ((k * g)⁻¹ * y * (k * g)) = ∑ i, α i g * φ i ((k * z i)⁻¹ * y * (k * z i)))
    (h : ↥d.H) :
    d.descentIntegrand x Ωx ψ f (k * g) h =
      ∑ i, α i g * d.descentIntegrand x Ωx ψ (d.descentTwist x (φ i)) (k * z i) h := by
  by_cases hh : h ∈ d.descentDomainH Ωx
  swap
  · simp [descentIntegrand_of_notMem hh]
  -- replace `h = c w` by `w ∈ Ω_x ∩ H(F)`
  obtain ⟨c, hc, w, ⟨hw, hwH⟩, e⟩ := hh
  have hmk : (QuotientGroup.mk h : d.HmodAGH) = QuotientGroup.mk (⟨w, hwH⟩ : ↥d.H) := by
    refine (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)).symm
    have := Subgroup.mem_center_iff.1 (d.AGH_le_center hc) w⁻¹
    rw [Subgroup.coe_mul, Subgroup.coe_inv, e, ← mul_assoc, this, mul_assoc, inv_mul_cancel,
      mul_one]
    exact hc
  have hw' : (⟨w, hwH⟩ : ↥d.H) ∈ d.descentDomainH Ωx := mem_descentDomainH_of_mem hw
  rw [descentIntegrand_eq_of_mk_eq hf _ hmk, descentIntegrand_of_mem hw']
  simp_rw [fun i => descentIntegrand_eq_of_mk_eq (x := x) (Ωx := Ωx) (ψ := ψ)
    ((hφ i).descentTwist (x := x) hW hV) (k * z i) hmk, descentIntegrand_of_mem hw',
    kernelIntegrand, descentTwist_conj (mul_mem hk (hz _))]
  have hη : (Real.sqrt (descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (w : d.ambientˣ)) : ℂ)
      ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2
        ((descentJac_nonneg _ _ _).lt_of_ne' (hΩ.descentJac_ne_zero w hw)))
  rw [(eq_inv_mul_iff_mul_eq₀ hη).2 (H w hw), Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `η^H_x` is continuous on `H_x(F)`. -/
private theorem continuous_descentJac_lieHZero : Continuous fun h : ↥(d.HxSub x) =>
    descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit (h : ↥d.H)) :=
  continuous_descentJac _
    (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal))
    (fun h => d.conjAd_mem_lieHZero h)
    fun h => congrArg (fun u : ↥d.G => ((u : d.ambientˣ) : d.ambient)) (mem_HxSub_iff.1 h.2)

/-- On `H_x(F)`, the integrand of `I_{φ'}(g)`, `g ∈ G_x(F)`, is continuous when `φ` is continuous on
`G_x(F)` and the support of `h ↦ φ(g⁻¹ h g)` does not meet the boundary of `Ω`: it is the extension
by `0` of a function continuous on `Ω`, where `η^G_x ≠ 0`. -/
private theorem continuous_descentIntegrand_descentTwist
    (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx)
    (hφ : Continuous fun z : ↥(Subgroup.centralizer {d.diag x}) => φ z) {g : ↥d.G}
    (hg : g ∈ Subgroup.centralizer {d.diag x})
    (hφΩ : Disjoint (tsupport fun h : ↥(d.HxSub x) => φ (g⁻¹ * h * g))
      (frontier (Subtype.val ⁻¹' d.descentDomainH Ωx))) :
    Continuous fun h : ↥(d.HxSub x) =>
      d.descentIntegrand x Ωx ψ (d.descentTwist x φ) g h := by
  have hcoe : Continuous fun h : ↥(d.HxSub x) => ((h : ↥d.H) : ↥d.G) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have hηG : Continuous fun h : ↥(d.HxSub x) =>
      descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (d.hUnit (h : ↥d.H)) :=
    continuous_descentJac _ (continuous_subtypeVal.comp hcoe)
      (fun h X hX => d.conj_mem_lie ((h : ↥d.H) : ↥d.G) hX)
      fun h => congrArg (fun u : ↥d.G => ((u : d.ambientˣ) : d.ambient)) (mem_HxSub_iff.1 h.2)
  have hφg : Continuous fun h : ↥(d.HxSub x) => φ (g⁻¹ * ((h : ↥d.H) : ↥d.G) * g) :=
    hφ.comp (((continuous_const.mul hcoe).mul continuous_const).subtype_mk fun h =>
      mul_mem (mul_mem (inv_mem hg) (d.coe_mem_centralizer h.2)) hg)
  have hfr : ∀ h ∈ frontier (Subtype.val ⁻¹' d.descentDomainH Ωx : Set ↥(d.HxSub x)),
      (fun h : ↥(d.HxSub x) => φ (g⁻¹ * h * g)) =ᶠ[𝓝 h] 0 := fun h hh =>
    notMem_tsupport_iff_eventuallyEq.1 (hφΩ.notMem_of_mem_right hh)
  refine continuous_indicator (s := Subtype.val ⁻¹' d.descentDomainH Ωx)
    (f := fun h : ↥(d.HxSub x) => (descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit h) : ℂ) *
      kernelIntegrand d ψ (d.descentTwist x φ) g h) (fun h hh => ?_) fun h hh => ?_
  · have h0 : φ (g⁻¹ * h * g) = 0 := (hfr h hh).eq_of_nhds
    simp only [kernelIntegrand, descentTwist_conj hg, h0, mul_zero, zero_mul]
  simp only [kernelIntegrand, descentTwist_conj hg]
  refine ((Complex.continuous_ofReal.comp continuous_descentJac_lieHZero).continuousAt.mul
    (ContinuousAt.mul ?_
      ((d.continuous_xi ψ).comp continuous_subtypeVal).continuousAt)).continuousWithinAt
  by_cases hh' : (h : ↥d.H) ∈ d.descentDomainH Ωx
  · exact ((Complex.continuous_ofReal.comp hηG.sqrt).continuousAt.inv₀
      (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ((descentJac_nonneg _ _ _).lt_of_ne'
        (descentJac_lie_ne_zero_of_mem_descentDomainH hΩ.descentJac_ne_zero hh'))))).mul
      hφg.continuousAt
  · -- at a boundary point `h ↦ φ(g⁻¹ h g)` vanishes near `h`
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hfr h ⟨hh, fun hi =>
      hh' (interior_subset (s := Subtype.val ⁻¹' d.descentDomainH Ωx) hi)⟩] with k hk
    exact (mul_eq_zero_of_right _ hk).symm

/-- **The integral defining `I_{φ'}(g)` converges** for `g ∈ G_x(F)` and `φ` continuous on `G_x(F)`,
`χ`-equivariant and compactly supported modulo `A_G(F)`, if the support of `h ↦ φ(g⁻¹ h g)` on
`H_x(F)` does not meet the boundary of `Ω`. -/
theorem integrable_descentIntegrand_descentTwist (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx)
    (hφ : Continuous fun z : ↥(Subgroup.centralizer {d.diag x}) => φ z)
    (hφχ : IsChiEquivariant d χ φ) (hφs : HasCompactSupportModAG d φ)
    (μx : Measure ↥(d.HxbSub x)) [IsFiniteMeasureOnCompacts μx] {g : ↥d.G}
    (hg : g ∈ Subgroup.centralizer {d.diag x})
    (hφΩ : Disjoint (tsupport fun h : ↥(d.HxSub x) => φ (g⁻¹ * h * g))
      (frontier (Subtype.val ⁻¹' d.descentDomainH Ωx))) :
    Integrable (fun y : ↥(d.HxbSub x) => d.descentIntegrand x Ωx ψ (d.descentTwist x φ) g
      (Quotient.out (y : d.HmodAGH))) μx := by
  have hq := isOpenQuotientMap_toHxb (d := d) (x := x)
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · rw [hq.isQuotientMap.continuous_iff]
    have := continuous_descentIntegrand_descentTwist (ψ := ψ) hΩ hφ hg hφΩ
    simp only [← descentIntegrand_out_toHxb (hφχ.descentTwist hW hV) g] at this
    exact this
  · -- the support is contained in that of the integrand of `K(φ', g)`
    have hs : HasCompactSupportModAG d (d.descentTwist x φ) := by
      obtain ⟨C, hC, h⟩ := hφs
      exact ⟨C, hC, fun y hy => h (right_ne_zero_of_mul hy)⟩
    refine ((hasCompactSupport_kernelIntegrand_out d ψ hs g).comp_isClosedEmbedding
      isClosed_HxbSub.isClosedEmbedding_subtypeVal).mono' fun y hy => subset_tsupport _ ?_
    by_contra h0
    refine hy ?_
    have h0' : kernelIntegrand d ψ (d.descentTwist x φ) g (Quotient.out (y : d.HmodAGH)) = 0 := by
      exact Function.notMem_support.1 h0
    beta_reduce
    by_cases hh : Quotient.out (y : d.HmodAGH) ∈ d.descentDomainH Ωx
    · rw [descentIntegrand_of_mem hh, h0', mul_zero]
    · exact descentIntegrand_of_notMem hh g

/-- The integrand of `I_f(g)` is measurable on `G(F) × H_x(F)`, for `f` continuous. -/
private theorem measurable_descentIntegrand (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx)
    (hfc : Continuous f) [MeasurableSpace ↥(d.HxSub x)] [BorelSpace ↥(d.HxSub x)] :
    Measurable fun p : ↥d.G × ↥(d.HxSub x) =>
      d.descentIntegrand x Ωx ψ f p.1 (p.2 : ↥d.H) := by
  have hcoe : Continuous fun p : ↥d.G × ↥(d.HxSub x) => ((p.2 : ↥d.H) : ↥d.G) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp _root_.continuous_snd)
  have hηH : Continuous fun p : ↥d.G × ↥(d.HxSub x) =>
      descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit (p.2 : ↥d.H)) :=
    (continuous_descentJac_lieHZero (d := d) (x := x)).comp _root_.continuous_snd
  have hK : Continuous fun p : ↥d.G × ↥(d.HxSub x) => kernelIntegrand d ψ f p.1 (p.2 : ↥d.H) :=
    (hfc.comp ((_root_.continuous_fst.inv.mul hcoe).mul _root_.continuous_fst)).mul
      ((d.continuous_xi ψ).comp (continuous_subtypeVal.comp _root_.continuous_snd))
  exact ((Complex.continuous_ofReal.comp hηH).mul hK).measurable.indicator
    ((isOpen_descentDomainH hΩ).preimage _root_.continuous_snd).measurableSet

/-- `I_f` is a measurable function on `G(F)/A_G(F)`, for `f` continuous. -/
theorem stronglyMeasurable_descentInner (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx)
    (hf : IsChiEquivariant d χ f) (hfc : Continuous f) (μx : Measure ↥(d.HxbSub x)) [SFinite μx] :
    StronglyMeasurable (d.descentInner x Ωx ψ f μx) := by
  have : LocallyCompactSpace ↥(d.HxSub x) :=
    (Set.isClosed_centralizer {d.diagH x}).isClosedEmbedding_subtypeVal.locallyCompactSpace
  borelize ↥(d.HxSub x)
  refine stronglyMeasurable_integral_of_comp_surjective (A := ↥d.G) (B := ↥(d.HxSub x))
    (p := (QuotientGroup.mk : ↥d.G → d.GmodAG)) (q := d.toHxb x) QuotientGroup.continuous_mk
    QuotientGroup.mk_surjective (continuous_toHxb (d := d) (x := x))
    (toHxb_surjective (d := d) (x := x)) (H := fun u y =>
      d.descentIntegrand x Ωx ψ f (Quotient.out u) (Quotient.out (y : d.HmodAGH))) ?_ μx
  simp only [descentIntegrand_out_out hf]
  exact measurable_descentIntegrand hΩ hfc

/-- **`I_f(k g) = ∑_i α_i(g) I_{φ_i'}(k z_i)`** for `k ∈ G_x(F)`, if `f` descends to
`(α_i, φ_i)` on `Ω_x` (Beuzart-Plessis, Astérisque 418, p. 251, the substitution of
`(^{kg} f)_{x,Ω_x}` in (11.6.3)). -/
theorem descentInner_eq_sum (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx)
    (hf : IsChiEquivariant d χ f) {ι : Type*} [Fintype ι] {α φ : ι → ↥d.G → ℂ}
    (hlift : d.IsDescentLift x Ωx f α φ)
    (hφc : ∀ i, Continuous fun z : ↥(Subgroup.centralizer {d.diag x}) => φ i z)
    (hφχ : ∀ i, IsChiEquivariant d χ (φ i)) (hφs : ∀ i, HasCompactSupportModAG d (φ i))
    (hφΩ : ∀ i, ∀ g ∈ Subgroup.centralizer {d.diag x},
      Disjoint (tsupport fun h : ↥(d.HxSub x) => φ i (g⁻¹ * h * g))
        (frontier (Subtype.val ⁻¹' d.descentDomainH Ωx)))
    (ψ : NontrivialAddChar F) (μx : Measure ↥(d.HxbSub x)) [IsFiniteMeasureOnCompacts μx]
    (g : ↥d.G) :
    ∃ z : ι → ↥d.G, (∀ i, z i ∈ Subgroup.centralizer {d.diag x}) ∧
      ∀ k ∈ Subgroup.centralizer {d.diag x},
        d.descentInner x Ωx ψ f μx (QuotientGroup.mk (k * g)) = ∑ i, α i g *
          d.descentInner x Ωx ψ (d.descentTwist x (φ i)) μx (QuotientGroup.mk (k * z i)) := by
  obtain ⟨z, hz, H⟩ := hlift.exists_translate g
  refine ⟨z, hz, fun k hk => ?_⟩
  simp_rw [descentInner_mk]
  rw [integral_congr_ae (Filter.Eventually.of_forall fun y =>
      descentIntegrand_eq_sum (ψ := ψ) hW hV hΩ hf hφχ hk hz (H k hk)
        (Quotient.out ((y : ↥(d.HxbSub x)) : d.HmodAGH))),
    integral_finsetSum _ fun i _ => (integrable_descentIntegrand_descentTwist hW hV hΩ (hφc i)
      (hφχ i) (hφs i) μx (mul_mem hk (hz i)) (hφΩ i _ (mul_mem hk (hz i)))).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-! ### The outer integrals -/

/-- `α_i` as a function on `Ḡ_x̄(F)\Ḡ(F)`. -/
private theorem continuous_hasCompactSupport_alpha {α : ↥d.G → ℂ} (hα : Continuous α)
    (hαz : ∀ z ∈ Subgroup.centralizer {d.diag x}, ∀ g, α (z * g) = α g)
    (hαc : ∃ C : Set ↥d.G, IsCompact C ∧
      Function.support α ⊆ (Subgroup.centralizer {d.diag x} : Set ↥d.G) * C) :
    Continuous (fun q => α (Quotient.out (CosetSpace.out (d.GxbSub x).subtype q : d.GmodAG))) ∧
      HasCompactSupport
        (fun q => α (Quotient.out (CosetSpace.out (d.GxbSub x).subtype q : d.GmodAG))) := by
  have : IsClosed ((d.GxbSub x).subtype.range : Set d.GmodAG) := by
    rw [Subgroup.range_subtype]; exact d.isClosed_GxbSub x
  -- `α` as a function on `G(F)/A_G(F)`
  have hval : ∀ g : ↥d.G, α (Quotient.out (QuotientGroup.mk g : d.GmodAG)) = α g :=
    comp_out_mk_of_invariant d.AG fun g a ha => by
      rw [Subgroup.mem_center_iff.1 (d.AG_le_center ha) g,
        hαz _ (Subgroup.center_le_centralizer _ (d.AG_le_center ha))]
  obtain ⟨C, hC, hs⟩ := hαc
  refine ⟨CosetSpace.continuous_comp_out (d.GxbSub x).subtype
      (Φ := fun u : d.GmodAG => α (Quotient.out u))
      ((QuotientGroup.isQuotientMap_mk (N := d.AG)).continuous_iff.2
        (hα.congr fun g => (hval g).symm)) ?_,
    CosetSpace.hasCompactSupport_comp_out (d.GxbSub x).subtype
      (Φ := fun u : d.GmodAG => α (Quotient.out u))
      (hC.image (QuotientGroup.continuous_mk (N := d.AG))) fun u hu => ?_⟩
  · rintro ⟨_, k, hk, rfl⟩ u
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
    exact (hval (k * g)).trans ((hαz k hk g).trans (hval g).symm)
  · obtain ⟨k, hk, c, hc, e⟩ := hs hu
    exact ⟨⟨QuotientGroup.mk k, k, hk, rfl⟩, _, ⟨c, hc, rfl⟩,
      (QuotientGroup.out_eq' u).symm.trans (congrArg QuotientGroup.mk e.symm)⟩

section Outer

variable (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
  {μx : Measure ↥(d.HxbSub x)} [μx.IsHaarMeasure] {μG : Measure ↥(d.GxbSub x)} [μG.IsHaarMeasure]
  {m₃ : Measure (CosetSpace (d.hxbToGxb x))} (hm₃ : IsWeilMeasure (d.hxbToGxb x) μG μx m₃)

include hss hm₃

/-- For `z ∈ Ḡ_x̄(F)`, right translation by `z` preserves the integral of `I_{φ'}` over
`H̄_x̄(F)\Ḡ_x̄(F)`. -/
private theorem descentInner_translate (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx)
    (hφ : IsChiEquivariant d χ φ) (z : ↥(d.GxbSub x)) :
    MeasurePreserving (CosetSpace.mulRight (d.hxbToGxb x) z) m₃ m₃ ∧
      ∀ p, d.descentInner x Ωx ψ φ μx
          (CosetSpace.out (d.hxbToGxb x) p * z : ↥(d.GxbSub x)) =
        d.descentInner x Ωx ψ φ μx
          (CosetSpace.out (d.hxbToGxb x) (CosetSpace.mulRight (d.hxbToGxb x) z p) :
            ↥(d.GxbSub x)) := by
  have := isMulRightInvariant_HxbSub hss μx
  have := isMulRightInvariant_GxbSub hss μG
  refine ⟨hm₃.measurePreserving_mulRight (d.isClosedEmbedding_hxbToGxb x) z, fun p => ?_⟩
  conv_rhs => rw [← CosetSpace.mk_out (d.hxbToGxb x) p, CosetSpace.mulRight_mk]
  exact (CosetSpace.apply_out_mk (d.hxbToGxb x)
    (Φ := fun u : ↥(d.GxbSub x) => d.descentInner x Ωx ψ φ μx u)
    (fun s u => descentInner_mul_left hss hΩ hφ μx s u) _).symm

/-- **The inner integral over `H̄_x̄(F)\Ḡ_x̄(F)`**: at `q ∈ Ḡ_x̄(F)\Ḡ(F)` the function
`p ↦ I_f(p q)` is `∑_i α_i(q) G_i(p)`, where `G_i` is a right translate of `I_{φ_i'}`. -/
private theorem exists_descentInner_eq_sum (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx)
    (hf : IsChiEquivariant d χ f) {ι : Type*} [Fintype ι] {α φ : ι → ↥d.G → ℂ}
    (hlift : d.IsDescentLift x Ωx f α φ)
    (hφc : ∀ i, Continuous fun z : ↥(Subgroup.centralizer {d.diag x}) => φ i z)
    (hφχ : ∀ i, IsChiEquivariant d χ (φ i)) (hφs : ∀ i, HasCompactSupportModAG d (φ i))
    (hφΩ : ∀ i, ∀ g ∈ Subgroup.centralizer {d.diag x},
      Disjoint (tsupport fun h : ↥(d.HxSub x) => φ i (g⁻¹ * h * g))
        (frontier (Subtype.val ⁻¹' d.descentDomainH Ωx)))
    (hint : ∀ i, Integrable (fun p => d.descentInner x Ωx ψ (d.descentTwist x (φ i)) μx
      (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x))) m₃)
    (q : CosetSpace (d.GxbSub x).subtype) :
    ∃ G : ι → CosetSpace (d.hxbToGxb x) → ℂ,
      (∀ p, d.descentInner x Ωx ψ f μx
          (((CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x)) : d.GmodAG) *
            CosetSpace.out (d.GxbSub x).subtype q) =
        ∑ i, α i (Quotient.out (CosetSpace.out (d.GxbSub x).subtype q : d.GmodAG)) * G i p) ∧
      ∀ i, Integrable (G i) m₃ ∧
        ∫⁻ p, ‖G i p‖ₑ ∂m₃ = ∫⁻ p, ‖d.descentInner x Ωx ψ (d.descentTwist x (φ i)) μx
          (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x))‖ₑ ∂m₃ ∧
        ∫ p, G i p ∂m₃ = ∫ p, d.descentInner x Ωx ψ (d.descentTwist x (φ i)) μx
          (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x)) ∂m₃ := by
  set u : d.GmodAG := CosetSpace.out (d.GxbSub x).subtype q
  obtain ⟨z, hz, H⟩ := descentInner_eq_sum hW hV hΩ hf hlift hφc hφχ hφs hφΩ ψ μx
    (Quotient.out u)
  let z' : ι → ↥(d.GxbSub x) := fun i => ⟨QuotientGroup.mk (z i), z i, hz i, rfl⟩
  have hT := fun i => descentInner_translate (ψ := ψ) hss hm₃ hΩ
    ((hφχ i).descentTwist (x := x) hW hV) (z' i)
  have hemb := fun i => (CosetSpace.mulRight (d.hxbToGxb x) (z' i)).measurableEmbedding
  refine ⟨fun i p => d.descentInner x Ωx ψ (d.descentTwist x (φ i)) μx
    (CosetSpace.out (d.hxbToGxb x) p * z' i : ↥(d.GxbSub x)), fun p => ?_, fun i => ?_⟩
  · obtain ⟨k, hk, e⟩ := (CosetSpace.out (d.hxbToGxb x) p).2
    have e1 : ((CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x)) : d.GmodAG) * u =
        QuotientGroup.mk (k * Quotient.out u) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', ← e]; rfl
    have e2 : ∀ i, ((CosetSpace.out (d.hxbToGxb x) p * z' i : ↥(d.GxbSub x)) : d.GmodAG) =
        QuotientGroup.mk (k * z i) := fun i => by
      rw [Subgroup.coe_mul, ← e]; rfl
    rw [e1, H k hk]
    simp only [e2]
  · simp only [(hT i).2]
    exact ⟨((hT i).1.integrable_comp_emb (hemb i)).2 (hint i),
      (hT i).1.lintegral_comp_emb (hemb i) fun p => ‖d.descentInner x Ωx ψ
        (d.descentTwist x (φ i)) μx (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x))‖ₑ,
      (hT i).1.integral_comp (hemb i) fun p => d.descentInner x Ωx ψ
        (d.descentTwist x (φ i)) μx (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x))⟩

variable {m₂ : Measure (CosetSpace (d.GxbSub x).subtype)}
  (hm₂ : IsWeilMeasure (d.GxbSub x).subtype d.measGmodAG μG m₂)

include hm₂

omit [μx.IsHaarMeasure] hm₃ in
/-- `α_i` is integrable on `Ḡ_x̄(F)\Ḡ(F)`. -/
private theorem integrable_alpha {ι : Type*} [Fintype ι] {α φ : ι → ↥d.G → ℂ}
    (hlift : d.IsDescentLift x Ωx f α φ) (i : ι) :
    Integrable (fun q => α i (Quotient.out (CosetSpace.out (d.GxbSub x).subtype q : d.GmodAG)))
      m₂ := by
  have := isMulRightInvariant_GxbSub hss μG
  have := hm₂.isFiniteMeasureOnCompacts continuous_subtypeVal
    (d.isClosed_GxbSub x).isClosedEmbedding_subtypeVal
  obtain ⟨h1, h2⟩ := continuous_hasCompactSupport_alpha (hlift.continuous i) (hlift.mul_left i)
    (hlift.exists_isCompact i)
  exact h1.integrable_of_hasCompactSupport h2

/-- The iterated integral of `‖I_f‖` over `Ḡ_x̄(F)\Ḡ(F)` and `H̄_x̄(F)\Ḡ_x̄(F)` is finite. -/
private theorem lintegral_descentInner_lt_top (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx)
    (hf : IsChiEquivariant d χ f) {ι : Type*} [Fintype ι]
    {α φ : ι → ↥d.G → ℂ} (hlift : d.IsDescentLift x Ωx f α φ)
    (hφc : ∀ i, Continuous fun z : ↥(Subgroup.centralizer {d.diag x}) => φ i z)
    (hφχ : ∀ i, IsChiEquivariant d χ (φ i)) (hφs : ∀ i, HasCompactSupportModAG d (φ i))
    (hφΩ : ∀ i, ∀ g ∈ Subgroup.centralizer {d.diag x},
      Disjoint (tsupport fun h : ↥(d.HxSub x) => φ i (g⁻¹ * h * g))
        (frontier (Subtype.val ⁻¹' d.descentDomainH Ωx)))
    (hint : ∀ i, Integrable (fun p => d.descentInner x Ωx ψ (d.descentTwist x (φ i)) μx
      (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x))) m₃) :
    ∫⁻ q, ∫⁻ p, ‖d.descentInner x Ωx ψ f μx
      (((CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x)) : d.GmodAG) *
        CosetSpace.out (d.GxbSub x).subtype q)‖ₑ ∂m₃ ∂m₂ < ∞ := by
  let β : ι → CosetSpace (d.GxbSub x).subtype → ℂ := fun i q =>
    α i (Quotient.out (CosetSpace.out (d.GxbSub x).subtype q : d.GmodAG))
  let C : ι → ℝ≥0∞ := fun i => ∫⁻ p, ‖d.descentInner x Ωx ψ (d.descentTwist x (φ i)) μx
    (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x))‖ₑ ∂m₃
  have hβ : ∀ i, Integrable (β i) m₂ := integrable_alpha hss hm₂ hlift
  -- the inner integral of `‖I_f‖` is at most `∑_i ‖α_i(q)‖ C_i`
  have hle : ∀ q, ∫⁻ p, ‖d.descentInner x Ωx ψ f μx
      (((CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x)) : d.GmodAG) *
        CosetSpace.out (d.GxbSub x).subtype q)‖ₑ ∂m₃ ≤ ∑ i, ‖β i q‖ₑ * C i := by
    intro q
    obtain ⟨G, hG, hGi⟩ := exists_descentInner_eq_sum hss hm₃ hW hV hΩ hf hlift hφc hφχ hφs
      hφΩ hint q
    calc _ ≤ ∫⁻ p, ∑ i, ‖β i q‖ₑ * ‖G i p‖ₑ ∂m₃ := lintegral_mono fun p => by
          rw [hG]
          exact (eNorm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => eNorm_mul _ _)
      _ = ∑ i, ‖β i q‖ₑ * C i := by
          rw [lintegral_finsetSum' _ fun i _ => (hGi i).1.aestronglyMeasurable.eNorm.const_mul _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lintegral_const_mul'' _ (hGi i).1.aestronglyMeasurable.eNorm, (hGi i).2.1]
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_finsetSum' _ fun i _ => (hβ i).aestronglyMeasurable.eNorm.mul_const _]
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  rw [lintegral_mul_const'' _ (hβ i).aestronglyMeasurable.eNorm]
  exact ENNReal.mul_lt_top (hβ i).2 (hint i).2

/-- **Convergence of the descent of `J`** (Beuzart-Plessis, Astérisque 418, pp. 251–252): if `f`
descends to `(α_i, φ_i)` on `Ω_x` and every `I_{φ_i'}`, `φ_i' = (η^G_x)^{-1/2} φ_i`, is integrable
on `H̄_x̄(F)\Ḡ_x̄(F)`, then `I_f` is integrable on `H̄_x̄(F)\Ḡ(F)`, provided that on `H_x(F)` the
supports of the conjugates of `φ_i` under `G_x(F)` do not meet the boundary of `Ω`.  Beuzart-Plessis
proves the integrability of `I_{φ_i'}` for tensors `φ_i = f' ⊗ f''` on `G'_x × G''_x`, from the
convergence of `J` for the datum of `G'_x` (Thm 8.1.1(ii)) and of `J^A` for `T_x`
(Thm 5.5.1(ii)). -/
theorem integrable_descentInner (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hΩ : IsGoodDomain d.G d.lie (d.diag x) Ωx)
    (hfc : Continuous f) (hf : IsChiEquivariant d χ f) {ι : Type*} [Fintype ι]
    {α φ : ι → ↥d.G → ℂ} (hlift : d.IsDescentLift x Ωx f α φ)
    (hφc : ∀ i, Continuous fun z : ↥(Subgroup.centralizer {d.diag x}) => φ i z)
    (hφχ : ∀ i, IsChiEquivariant d χ (φ i)) (hφs : ∀ i, HasCompactSupportModAG d (φ i))
    (hφΩ : ∀ i, ∀ g ∈ Subgroup.centralizer {d.diag x},
      Disjoint (tsupport fun h : ↥(d.HxSub x) => φ i (g⁻¹ * h * g))
        (frontier (Subtype.val ⁻¹' d.descentDomainH Ωx)))
    (hint : ∀ i, Integrable (fun p => d.descentInner x Ωx ψ (d.descentTwist x (φ i)) μx
      (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x))) m₃)
    {m₁ : Measure (CosetSpace (d.hxbToGbar x))}
    (hm₁ : IsWeilMeasure (d.hxbToGbar x) d.measGmodAG μx m₁) :
    Integrable (fun p => d.descentInner x Ωx ψ f μx (CosetSpace.out (d.hxbToGbar x) p)) m₁ := by
  have := isMulRightInvariant_HxbSub hss μx
  have := isMulRightInvariant_GxbSub hss μG
  exact integrable_of_lintegral_stages_lt_top_of_invariant (ι := d.hxbToGxb x)
    (j := (d.GxbSub x).subtype) (d.isClosedEmbedding_hxbToGxb x)
    (d.isClosed_GxbSub x).isClosedEmbedding_subtypeVal hm₁ hm₃ hm₂
    (stronglyMeasurable_descentInner hΩ hf hfc μx) (descentInner_mul_left hss hΩ hf μx)
    (lintegral_descentInner_lt_top hss hm₃ hm₂ hW hV hΩ hf hlift hφc hφχ hφs hφΩ hint)

/-- **The descent of `J` for a function that descends to `Ω_x`** (Beuzart-Plessis, Astérisque 418,
(11.6.3) and p. 252; Thesis, proof of Prop 12.3.1): under the hypotheses of
`integrable_descentInner`,
`J(f) = |C_x|⁻¹ ∑_i (∫_{Ḡ_x̄(F)\Ḡ(F)} α_i) (∫_{H̄_x̄(F)\Ḡ_x̄(F)} I_{φ_i'})`. -/
theorem distribJ_eq_sum_of_isDescentLift {hx : IsNondeg (d.QW.comp (fixedSub x).subtype)}
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    {N : Set ↥d.G} {N' : Set ↥(d.restrictFix x hx).G} {N'' : Set ↥(d.torusOf x)}
    {Ω' : Set ↥(d.restrictFix x hx).G} {Ω'' : Set ↥(d.torusOf x)}
    (hp : d.IsDiagProductDomain hx N N' N'' Ω' Ω'') (hs : d.IsDiagSignDomain hx Ω' Ω'')
    (hP : ∀ g' ∈ Ω', (d.restrictFix x hx).diag ((d.restrictFix x hx).fst g') ∈ Ω')
    (hfc : Continuous f) (hf : IsChiEquivariant d χ f) (hfs : HasCompactSupportModAG d f)
    (hfΩ : Function.support f ⊆ (d.AG : Set ↥d.G) * d.conjSat (d.centProdSet hx Ω' Ω''))
    {ι : Type*} [Fintype ι] {α φ : ι → ↥d.G → ℂ}
    (hlift : d.IsDescentLift x (d.centProdSet hx Ω' Ω'') f α φ)
    (hφc : ∀ i, Continuous fun z : ↥(Subgroup.centralizer {d.diag x}) => φ i z)
    (hφχ : ∀ i, IsChiEquivariant d χ (φ i)) (hφs : ∀ i, HasCompactSupportModAG d (φ i))
    (hint : ∀ i, Integrable (fun p => d.descentInner x (d.centProdSet hx Ω' Ω'') ψ
      (d.descentTwist x (φ i)) μx (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x))) m₃) :
    distribJ d ψ f = (Nat.card (d.pmQuot x) : ℂ)⁻¹ * ∑ i,
      (∫ q, α i (Quotient.out (CosetSpace.out (d.GxbSub x).subtype q : d.GmodAG)) ∂m₂) *
        ∫ p, d.descentInner x (d.centProdSet hx Ω' Ω'') ψ (d.descentTwist x (φ i)) μx
          (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x)) ∂m₃ := by
  have := isMulRightInvariant_HxbSub hss μx
  -- `Ω` is open and closed in `H_x(F)`, so its boundary is empty
  have hφΩ : ∀ i, ∀ g ∈ Subgroup.centralizer {d.diag x},
      Disjoint (tsupport fun h : ↥(d.HxSub x) => φ i (g⁻¹ * h * g))
        (frontier (Subtype.val ⁻¹' d.descentDomainH (d.centProdSet hx Ω' Ω''))) := fun _ _ _ => by
    rw [IsClopen.frontier_eq ⟨isClosed_descentDomainH hp, isOpen_descentDomainH hp.isGoodDomain⟩]
    exact Set.disjoint_empty _
  obtain ⟨m₁, hm₁, -⟩ := weil_quotient_radon (d.hxbToGbar x)
    (d.isClosedEmbedding_hxbToGbar x).continuous (d.isClosedEmbedding_hxbToGbar x) d.measGmodAG μx
  rw [distribJ_eq_descent_centralizer hW hss hp hs hP μx μG χ ψ hfc hf hfs hfΩ hm₁
    (integrable_descentInner hss hm₃ hm₂ hW hV hp.isGoodDomain hfc hf hlift hφc hφχ hφs hφΩ hint
      hm₁) hm₂ hm₃]
  congr 1
  have hβ := integrable_alpha hss hm₂ hlift
  calc _ = ∫ q, ∑ i, α i (Quotient.out (CosetSpace.out (d.GxbSub x).subtype q : d.GmodAG)) *
        ∫ p, d.descentInner x (d.centProdSet hx Ω' Ω'') ψ (d.descentTwist x (φ i)) μx
          (CosetSpace.out (d.hxbToGxb x) p : ↥(d.GxbSub x)) ∂m₃ ∂m₂ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
        obtain ⟨G, hG, hGi⟩ := exists_descentInner_eq_sum hss hm₃ hW hV hp.isGoodDomain hf
          hlift hφc hφχ hφs hφΩ hint q
        simp only [hG]
        rw [integral_finsetSum _ fun i _ => (hGi i).1.const_mul _]
        exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, (hGi i).2.2]
    _ = _ := by
        rw [integral_finsetSum _ fun i _ => (hβ i).mul_const _]
        exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _

end Outer

end GGPData

end GSpinGGP
