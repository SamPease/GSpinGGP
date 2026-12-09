/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Literature.GxLift
import GSpinGGP.Sanity.GxThetaBP
import GSpinGGP.Sanity.LieAudit
import GSpinGGP.Sanity.AxiomRedTeam.TxHarmonic

/-!
# Checks of `bp_prop_5_7_1_diag`

The axiom of `Literature/GxLift.lean` (Beuzart-Plessis Prop. 5.7.1 at `diag x`).

* **`φ = 0`**: `0` is strongly cuspidal on `G_x` (`isGxStronglyCuspidal_zero`) and
  `θ^{G_x}_0 = 0` (`thetaGxBP_zero`), so `f̃ = 0` satisfies every clause on `f̃`; the only content
  left at `φ = 0` is the function `α` on `G_x(F)\G(F)` with `∫ α = 1`.
* **(V) at `diag x` central (e.g. `x = 1`), `φ = 0`, on every datum and for every Haar measure
  `μ`** (`bp_prop_5_7_1_diag_check_central_zero`, `bp_prop_5_7_1_diag_check_one_zero`):
  `G_x = G`, the quotient `G_x(F)\G(F)` is a point, and `α` is the constant `1 / m(pt)` for the
  Weil measure `m` of `Measure.haar` and `μ`.  The statement is the axiom's instance
  (`type_of%`), proved without the axiom, under the extra hypothesis that `μ` is right invariant
  (true, as `G_x = G` is unimodular, but not formalized for `G_x`).
* **`x = 1`, `φ ≠ 0`**: at the presentations `K_x = K` coming from an Iwasawa subgroup of `G`
  and `μ` the Haar measure of `G(F)` carried to `G_1(F)`, the right side of (i) is `θ_φ`
  (`GxThetaBPCheck.thetaGxBP_one_eq_thetaF`, in `Sanity/GxThetaBP.lean`).
* **Hypotheses satisfiable** (`toyD_hyps`): on the toy datum (`G ≅ F^× × F^×`), at `x = 1` with
  `Ω_x` a compact open subgroup of `G(F)`, every hypothesis of the axiom holds, with `φ = 0`.  So
  the axiom is not vacuous.
* **Measure scaling** (`bp_prop_5_7_1_diag_smul_measure`): if `(f̃, α)` witness the conclusion
  for `μ`, then `(c f̃, c α)` witness it for `c μ` (`0 < c < ∞`), for `μ` right invariant.  So
  the statement for one Haar measure `μ` gives it for all, and is homogeneous of the right
  degree: `θ^{G_x}` is linear in `μ` and the Weil measure of `Measure.haar` and `c μ` is
  `c⁻¹` times that of `μ`.
* **Automation probes** (`automation_probe`, `automation_probe_with_siblings`): the axiom applied
  on the toy datum at `x = 1`, `φ = 0`, with the conclusion destructured and specialized, alone
  and together with the three axioms of `Literature/TxHarmonic.lean` applied at `x = 1`;
  `simp_all` does not prove `False`, and does with one planted false fact (checked outside the
  library).

Consistency with the axioms of `Literature/TxHarmonic.lean`: they concern the factor `T_x` of
`G_x` and quasi-characters on `T_x`, while this axiom concerns `θ^{G_x}_φ` written with the Levi
data of `G`; no statement links the two (the comparison of `thetaGxBP` with `gxThetaRead` is not
an axiom), so they can only interact through `thetaF`, which the probe puts in one context.

Not covered: `diag x` not central (the content of the axiom: a lift from a proper subgroup
`G_x`, and the existence of `α` on the non-trivial quotient `G_x(F)\G(F)`); non-vacuity of the
hypotheses of (i) (a regular `y` with `L.IsMx y` and a `K_x` with `IsSpecialVia`; no instance is
exhibited, which needs a reduced Levi datum and a special compact subgroup for `restrictFix`), in
particular `IsSpecialVia` for the `K_x` of `GxThetaBPCheck.gxIwasawaKOne`; and (i) at `x = 1` for
`K_x` other than those of `GxThetaBPCheck.gxIwasawaKOne`.
-/

noncomputable section

open MeasureTheory Topology Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP.AxiomRedTeam.GxLiftCheck

open GGPData GGPData.ReducedLeviDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## `φ = 0` -/

/-- `0` is strongly cuspidal on `G_x`. -/
theorem isGxStronglyCuspidal_zero (d : GGPData F) (x : ↥(GSpin d.QW)) :
    d.IsGxStronglyCuspidal x 0 := by
  intro FW FV _ _ p _
  simp only [Pi.zero_apply, integral_zero, and_true]
  exact integrable_zero _ _ _

/-- `0` is strongly cuspidal on `G`. -/
theorem isStronglyCuspidal_zero (d : GGPData F) : IsStronglyCuspidal d 0 := by
  intro FW FV _ p _
  simp only [Pi.zero_apply, integral_zero, and_true]
  exact integrable_zero _ _ _

/-- `θ^{G_x}_0 = 0`. -/
theorem thetaGxBP_zero {d : GGPData F} {x : ↥(GSpin d.QW)} (L : d.ReducedLeviDatum)
    (Kx : d.GxIwasawaK x L.M) (μ : Measure ↥(Subgroup.centralizer {d.diag x})) (y : ↥d.G) :
    L.thetaGxBP Kx μ 0 y = 0 := by
  unfold ReducedLeviDatum.thetaGxBP
  split_ifs <;> simp

/-- `x = 1` satisfies the hypothesis `hx`: the fixed space of `1` is `W`. -/
theorem isNondeg_fixedSub_one (d : GGPData F) :
    IsNondeg (d.QW.comp (fixedSub (1 : ↥(GSpin d.QW))).subtype) := by
  unfold IsNondeg
  have key : ∀ v : ↥(fixedSub (1 : ↥(GSpin d.QW))),
      (∀ w, bform (d.QW.comp (fixedSub (1 : ↥(GSpin d.QW))).subtype) v w = 0) → v = 0 :=
    fun v hv => Subtype.ext (d.nondeg.1 _ fun w => by
      have := hv ⟨w, by rw [fixedSub_one_eq_top]; trivial⟩
      rwa [bform_comp_subtype] at this)
  refine ⟨key, fun w hw => key w fun v => ?_⟩
  rw [bform_comp_subtype, QuadraticMap.associated_isSymm]
  have := hw v
  rwa [bform_comp_subtype] at this

/-! ## (V) at `x = 1`, `φ = 0`, on every datum -/

/-- For `diag x` central, `G_x = G`. -/
theorem mem_centralizer_of_central {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hcen : ∀ g : ↥d.G, g * d.diag x = d.diag x * g) (g : ↥d.G) :
    g ∈ Subgroup.centralizer {d.diag x} := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact hcen g

/-- For `diag x` central, the coset space `G_x(F)\G(F)` is a point. -/
theorem subsingleton_cosetSpace_of_central {d : GGPData F} {x : ↥(GSpin d.QW)}
    (hcen : ∀ g : ↥d.G, g * d.diag x = d.diag x * g) :
    Subsingleton (CosetSpace (Subgroup.centralizer {d.diag x}).subtype) := by
  refine ⟨fun a b => ?_⟩
  induction a using CosetSpace.ind with | h g => ?_
  induction b using CosetSpace.ind with | h g' => ?_
  rw [CosetSpace.mk_eq_mk_iff, CosetSpace.rel_iff]
  exact ⟨⟨g' * g⁻¹, mem_centralizer_of_central hcen _⟩, by simp⟩

/-- **(V) for `bp_prop_5_7_1_diag` at `diag x` central and `φ = 0`** (e.g. `x = 1`,
`GxThetaBPCheck.centralizer_diag_one`), on every datum, for every `Ω_x` satisfying the hypotheses
and every right invariant Haar measure `μ` on `G_x(F)`: the statement is the axiom's instance,
proved without the axiom (`f̃ = 0`, `α` the constant `1 / m(pt)`). -/
theorem bp_prop_5_7_1_diag_check_central_zero (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hcen : ∀ g : ↥d.G, g * d.diag x = d.diag x * g)
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet)
    {Ωx : Set ↥d.G} (hgood : IsGoodDomain d.G d.lie (d.diag x) Ωx) (hxΩ : d.diag x ∈ Ωx)
    (hrc : ∃ K : Set ↥d.G, IsCompact K ∧ ∀ y ∈ Ωx, ∃ g : ↥d.G, g * d.diag x = d.diag x * g ∧
        ∃ k ∈ K, y = g * k * g⁻¹)
    (μ : Measure ↥(Subgroup.centralizer {d.diag x})) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    type_of% (bp_prop_5_7_1_diag d hx hW hV hxss hell hgood hxΩ hrc (φ := 0)
      (fun _ h => (h rfl).elim) HasCompactSupport.zero
      (by simp only [Pi.zero_apply]; exact IsLocallyConstant.const (0 : ℂ))
      (isGxStronglyCuspidal_zero d x) μ) := by
  set ι := (Subgroup.centralizer {d.diag x}).subtype
  have hcl : IsClosedEmbedding ι :=
    (Set.isClosed_centralizer {d.diag x}).isClosedEmbedding_subtypeVal
  obtain ⟨m₀, hm₀, -⟩ := weil_quotient ι continuous_subtypeVal hcl Measure.haar μ
  have := subsingleton_cosetSpace_of_central hcen
  have hfin : IsFiniteMeasureOnCompacts m₀ :=
    hm₀.isFiniteMeasureOnCompacts continuous_subtypeVal hcl
  have hlt : m₀ Set.univ < ⊤ := (Set.subsingleton_of_subsingleton).isCompact.measure_lt_top
  have hne : m₀ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.2 (hm₀.ne_zero)
  have hr : (m₀ Set.univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hne, hlt.ne⟩
  refine ⟨0, zero_mem _, isStronglyCuspidal_zero d, fun _ h => (h rfl).elim, ?_,
    fun _ => (((m₀ Set.univ).toReal)⁻¹ : ℂ), IsLocallyConstant.const _, fun _ _ _ => rfl,
    ⟨{1}, isCompact_singleton, fun g _ => ⟨g, mem_centralizer_of_central hcen g, 1,
      rfl, mul_one g⟩⟩, ?_, fun g => ⟨1, one_mem _, fun y _ => by simp⟩⟩
  · intro y _ _ L Kx _ _
    rw [thetaF_zero_fun, thetaGxBP_zero]
    simp
  · intro m hm
    rw [IsWeilMeasure.unique continuous_subtypeVal hcl hm hm₀, integral_const, measureReal_def,
      Complex.real_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hr,
      Complex.ofReal_one]

/-- The instance at `x = 1`. -/
theorem bp_prop_5_7_1_diag_check_one_zero (d : GGPData F)
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hell : d.diag 1 ∈ closure d.ellRegSet)
    {Ωx : Set ↥d.G} (hgood : IsGoodDomain d.G d.lie (d.diag 1) Ωx) (hxΩ : d.diag 1 ∈ Ωx)
    (hrc : ∃ K : Set ↥d.G, IsCompact K ∧ ∀ y ∈ Ωx, ∃ g : ↥d.G, g * d.diag 1 = d.diag 1 * g ∧
        ∃ k ∈ K, y = g * k * g⁻¹)
    (μ : Measure ↥(Subgroup.centralizer {d.diag 1})) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    type_of% (bp_prop_5_7_1_diag d (isNondeg_fixedSub_one d) hW hV (isSS_one_W d) hell hgood
      hxΩ hrc (φ := 0) (fun _ h => (h rfl).elim) HasCompactSupport.zero
      (by simp only [Pi.zero_apply]; exact IsLocallyConstant.const (0 : ℂ))
      (isGxStronglyCuspidal_zero d 1) μ) :=
  bp_prop_5_7_1_diag_check_central_zero d (fun g => by rw [map_one, one_mul, mul_one])
    (isNondeg_fixedSub_one d) hW hV (isSS_one_W d) hell hgood hxΩ hrc μ

/-! ## Measure scaling -/

/-- `θ_{a f} = a θ_f`. -/
theorem thetaF_const_smul (d : GGPData F) (a : ℂ) (f : ↥d.G → ℂ) (y : ↥d.G) :
    thetaF d (a • f) y = a * thetaF d f y := by
  unfold thetaF
  split_ifs
  · cases d.thetaPres (d.centG y) with
    | none => simp
    | some p =>
      change p.1.thetaFBP p.2 (a • f) y = a * p.1.thetaFBP p.2 f y
      rw [thetaFBP_eq_integral, thetaFBP_eq_integral]
      unfold weightedIntegrand
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
      ring
  · simp

theorem isStronglyCuspidal_const_smul {d : GGPData F} (a : ℂ) {f : ↥d.G → ℂ}
    (hf : IsStronglyCuspidal d f) : IsStronglyCuspidal d (a • f) := by
  intro FW FV hp p hpP
  obtain ⟨h1, h2⟩ := hf FW FV hp p hpP
  simp only [Pi.smul_apply, smul_eq_mul]
  exact ⟨h1.const_mul a, by rw [integral_const_mul, h2, mul_zero]⟩

/-- **Measure scaling**: the conclusion of `bp_prop_5_7_1_diag` for `μ` gives it for `c μ`,
`0 < c < ∞`, with `(f̃, α)` replaced by `(c f̃, c α)` (for `μ` right invariant). -/
theorem bp_prop_5_7_1_diag_smul_measure (d : GGPData F) {x : ↥(GSpin d.QW)}
    (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (hxss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hell : d.diag x ∈ closure d.ellRegSet)
    {Ωx : Set ↥d.G} (hgood : IsGoodDomain d.G d.lie (d.diag x) Ωx) (hxΩ : d.diag x ∈ Ωx)
    (hrc : ∃ K : Set ↥d.G, IsCompact K ∧ ∀ y ∈ Ωx, ∃ g : ↥d.G, g * d.diag x = d.diag x * g ∧
        ∃ k ∈ K, y = g * k * g⁻¹)
    {φ : ↥d.G → ℂ} (hφΩ : ∀ g, φ g ≠ 0 → g ∈ Ωx) (hφc : HasCompactSupport φ)
    (hφlc : IsLocallyConstant fun z : ↥(Subgroup.centralizer {d.diag x}) => φ z)
    (hφsc : d.IsGxStronglyCuspidal x φ)
    (μ : Measure ↥(Subgroup.centralizer {d.diag x})) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {c : ENNReal} (hc0 : c ≠ 0) (hc : c ≠ ⊤) [(c • μ).IsHaarMeasure]
    (h : type_of% (bp_prop_5_7_1_diag d hx hW hV hxss hell hgood hxΩ hrc hφΩ hφc hφlc hφsc μ)) :
    type_of% (bp_prop_5_7_1_diag d hx hW hV hxss hell hgood hxΩ hrc hφΩ hφc hφlc hφsc
      (c • μ)) := by
  obtain ⟨ft, hft, hsc, hsupp, hi, α, hαlc, hαinv, hαC, hαint, hii⟩ := h
  set a : ℂ := (c.toReal : ℂ)
  have hr : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hc0, hc⟩
  refine ⟨a • ft, Submodule.smul_mem _ a hft, isStronglyCuspidal_const_smul a hsc,
    fun g hg => hsupp g (fun h0 => hg (by simp [h0])), ?_, a • α, hαlc.comp (a • ·),
    fun z hz g => by simp only [Pi.smul_apply, hαinv z hz g],
    hαC.imp fun C hC => ⟨hC.1, (Function.support_const_smul_subset a α).trans hC.2⟩, ?_, ?_⟩
  · intro y hy hreg L Kx hMx hsp
    have hdc := L.isDcMeasure_dcMeasure hMx.exists_isDcMeasure
    have : (L.dcMeasure y).IsHaarMeasure := hdc.1
    have : (L.dcMeasure y).IsMulRightInvariant :=
      isMulRightInvariant_of_mem_regularSet hMx.regular _
    rw [thetaF_const_smul, L.thetaGxBP_smul_measure Kx μ φ hc0 hc, ← hi y hy hreg L Kx hMx hsp]
    ring
  · intro m hm
    have hm' : IsWeilMeasure (Subgroup.centralizer {d.diag x}).subtype Measure.haar μ (c • m) := by
      have := hm.smul_right (ENNReal.inv_ne_zero.2 hc) (ENNReal.inv_ne_top.2 hc0)
      rwa [smul_smul, ENNReal.inv_mul_cancel hc0 hc, one_smul, inv_inv] at this
    have h1 := hαint _ hm'
    rw [integral_smul_measure] at h1
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rw [← h1, Complex.real_smul]
  · intro g
    obtain ⟨z, hz, hzy⟩ := hii g
    refine ⟨z, hz, fun y hy => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm, hzy y hy]
    ring

/-! ## The hypotheses hold on the toy datum -/

section Toy

local notation "𝕋" => (Sanity.toyD (F := F))

/-- A compact open subgroup of the toy `G(F)` (van Dantzig). -/
theorem toyD_exists_compactOpen :
    ∃ U : Subgroup ↥(𝕋).G, IsOpen (U : Set ↥(𝕋).G) ∧ IsCompact (U : Set ↥(𝕋).G) := by
  have : TotallyDisconnectedSpace ↥(𝕋).G := totallyDisconnectedSpace_subgroup F _ _
  obtain ⟨U, h1, h2, -⟩ := exists_compactOpenSubgroup_subset (G₀ := ↥(𝕋).G) Set.univ
    Filter.univ_mem
  exact ⟨U, h1, h2⟩

theorem toyD_diag_one : (𝕋).diag 1 = 1 := map_one _

/-- **`hgood`** on the toy datum at `x = 1`, for `Ω_x` an open subgroup of `G(F)`: conjugation
is trivial (`G` is abelian) and `η_1^G ≡ 1` (`𝔤_1 = 𝔤`). -/
theorem toyD_isGoodDomain (U : Subgroup ↥(𝕋).G) (hU : IsOpen (U : Set ↥(𝕋).G)) :
    IsGoodDomain (𝕋).G (𝕋).lie ((𝕋).diag 1) (U : Set ↥(𝕋).G) where
  commute y _ := by rw [toyD_diag_one, one_mul, mul_one]
  isOpen := hU.preimage continuous_subtypeVal
  isClosed := (U.isClosed_of_isOpen hU).preimage continuous_subtypeVal
  conj_mem g _ y hy := by rw [Sanity.toyD_G_comm g y, mul_inv_cancel_right]; exact hy
  descentJac_ne_zero y _ := by
    have hconj : ∀ X ∈ (𝕋).lie.toSubmodule, conjAd F ((y : ↥(𝕋).G) : (𝕋).ambientˣ) X ∈
        (𝕋).lie.toSubmodule := fun X hX => by
      have : conjAd F ((y : ↥(𝕋).G) : (𝕋).ambientˣ) X = X := by
        show ((y : (𝕋).ambientˣ) : (𝕋).ambient) * X * (((y : (𝕋).ambientˣ)⁻¹ : _) : _) = X
        rw [Sanity.toyD_ambient_comm _ X, mul_assoc, Units.mul_inv, mul_one]
      rwa [this]
    rw [toyD_diag_one, descentJac_ne_zero_iff hconj (by simp)]
    intro Y _ _
    simp
  commute_of_conj_mem g _ _ _ := by rw [toyD_diag_one, one_mul, mul_one]

theorem toyD_one_mem (U : Subgroup ↥(𝕋).G) : (𝕋).diag 1 ∈ (U : Set ↥(𝕋).G) := by
  rw [toyD_diag_one]; exact U.one_mem

/-- **`hrc`** on the toy datum, for `Ω_x` compact. -/
theorem toyD_hrc (U : Subgroup ↥(𝕋).G) (hU : IsCompact (U : Set ↥(𝕋).G)) :
    ∃ K : Set ↥(𝕋).G, IsCompact K ∧ ∀ y ∈ (U : Set ↥(𝕋).G), ∃ g : ↥(𝕋).G,
      g * (𝕋).diag 1 = (𝕋).diag 1 * g ∧ ∃ k ∈ K, y = g * k * g⁻¹ :=
  ⟨U, hU, fun y hy => ⟨1, by simp, y, hy, by simp⟩⟩

/-- **`hell`** on the toy datum at `x = 1`: the elliptic regular set is all of `G(F)`. -/
theorem toyD_hell : (𝕋).diag 1 ∈ closure (𝕋).ellRegSet := by
  rw [Sanity.toyD_ellRegSet, closure_univ]; trivial

theorem isLocallyConstant_zero (d : GGPData F) (x : ↥(GSpin d.QW)) :
    IsLocallyConstant fun z : ↥(Subgroup.centralizer {d.diag x}) => (0 : ↥d.G → ℂ) z := by
  simp only [Pi.zero_apply]; exact IsLocallyConstant.const (0 : ℂ)

/-- **The hypotheses of `bp_prop_5_7_1_diag` hold together** on the toy datum, at `x = 1`, with
`Ω_x` a compact open subgroup of `G(F)` and `φ = 0`: the axiom is not vacuous. -/
theorem toyD_hyps :
    IsNondeg ((𝕋).QW.comp (fixedSub (1 : ↥(GSpin (𝕋).QW))).subtype) ∧
      ¬ IsHypPlane (𝕋).QW ∧ ¬ IsHypPlane (𝕋).QV ∧
      IsSS F (((1 : ↥(GSpin (𝕋).QW)) : (CliffordAlgebra (𝕋).QW)ˣ) : CliffordAlgebra (𝕋).QW) ∧
      (𝕋).diag 1 ∈ closure (𝕋).ellRegSet ∧
      ∃ Ωx : Set ↥(𝕋).G, IsGoodDomain (𝕋).G (𝕋).lie ((𝕋).diag 1) Ωx ∧ (𝕋).diag 1 ∈ Ωx ∧
        (∃ K : Set ↥(𝕋).G, IsCompact K ∧ ∀ y ∈ Ωx, ∃ g : ↥(𝕋).G,
          g * (𝕋).diag 1 = (𝕋).diag 1 * g ∧ ∃ k ∈ K, y = g * k * g⁻¹) ∧
        (∀ g, (0 : ↥(𝕋).G → ℂ) g ≠ 0 → g ∈ Ωx) ∧ (𝕋).IsGxStronglyCuspidal 1 0 := by
  obtain ⟨U, hUo, hUc⟩ := toyD_exists_compactOpen (F := F)
  exact ⟨isNondeg_fixedSub_one _, Sanity.toyD_not_isHypPlane_QW, Sanity.toyD_not_isHypPlane_QV,
    isSS_one_W _, toyD_hell, U, toyD_isGoodDomain U hUo, toyD_one_mem U, toyD_hrc U hUc,
    fun _ h => (h rfl).elim, isGxStronglyCuspidal_zero _ 1⟩

end Toy

/-! ## Automation probes

Each probe instantiates the axiom on the toy datum at `x = 1`, `Ω_x` a compact open subgroup,
`φ = 0`, `μ = Measure.haar`, destructures the conclusion, specializes (ii) at `g = 1` and `y = 1`,
and checks that `simp_all` does not prove `False`.  Both probes are live: the same context plus
one planted false fact (`¬ IsStronglyCuspidal d f̃` for the lift `f̃` the axiom provides) lets
`simp_all` prove `False` (checked outside the library). -/

set_option maxHeartbeats 400000 in
-- elaborating the instantiated axiom.
/-- **Automation probe on `bp_prop_5_7_1_diag`**. -/
theorem automation_probe {F : Type} [NontriviallyNormedField F] [PAdicField F] : True := by
  obtain ⟨U, hUo, hUc⟩ := toyD_exists_compactOpen (F := F)
  obtain ⟨ft, hft, hsc, hsupp, hi, α, hαlc, hαinv, hαC, hαint, hii⟩ :=
    bp_prop_5_7_1_diag (Sanity.toyD (F := F)) (isNondeg_fixedSub_one _)
      Sanity.toyD_not_isHypPlane_QW Sanity.toyD_not_isHypPlane_QV (isSS_one_W _) toyD_hell
      (toyD_isGoodDomain U hUo) (toyD_one_mem U) (toyD_hrc U hUc) (φ := 0)
      (fun _ h => (h rfl).elim) HasCompactSupport.zero (isLocallyConstant_zero _ 1)
      (isGxStronglyCuspidal_zero _ 1) Measure.haar
  obtain ⟨z, hz, hzy⟩ := hii 1
  have h1 := hzy 1 U.one_mem
  fail_if_success (exfalso; simp_all; done)
  trivial

set_option maxHeartbeats 1000000 in
-- `simp_all` works through the integral hypotheses of the instantiated axioms.
set_option synthInstance.maxHeartbeats 200000 in
/-- **Automation probe on `bp_prop_5_7_1_diag` with the axioms of `Literature/TxHarmonic.lean`**,
all applied at `x = 1` on the toy datum (the latter at `f = f' = 0`, `ω₀ = univ`). -/
theorem automation_probe_with_siblings {F : Type} [NontriviallyNormedField F] [PAdicField F] :
    True := by
  obtain ⟨U, hUo, hUc⟩ := toyD_exists_compactOpen (F := F)
  obtain ⟨ft, hft, hsc, hsupp, hi, α, hαlc, hαinv, hαC, hαint, hii⟩ :=
    bp_prop_5_7_1_diag (Sanity.toyD (F := F)) (isNondeg_fixedSub_one _)
      Sanity.toyD_not_isHypPlane_QW Sanity.toyD_not_isHypPlane_QV (isSS_one_W _) toyD_hell
      (toyD_isGoodDomain U hUo) (toyD_one_mem U) (toyD_hrc U hUc) (φ := 0)
      (fun _ h => (h rfl).elim) HasCompactSupport.zero (isLocallyConstant_zero _ 1)
      (isGxStronglyCuspidal_zero _ 1) Measure.haar
  obtain ⟨z, hz, hzy⟩ := hii 1
  have h1 := hzy 1 U.one_mem
  have hss := isSS_one_W (Sanity.toyD (F := F))
  have hell := TxHarmonicCheck.hell_one (Sanity.toyD (F := F))
  have h2 := bp_thm_5_5_1_ii_tx (Sanity.toyD (F := F)) 1 hss hell 0 0 (zero_mem _) (zero_mem _)
    isTxStronglyCuspidal_zero
  obtain ⟨h3a, h3b, h3c, h3d⟩ := bp_thm_5_5_1_iv_tx_ell (Sanity.toyD (F := F)) 1 hss hell 0 0
    (zero_mem _) (zero_mem _) isTxStronglyCuspidal_zero isTxStronglyCuspidal_zero
  obtain ⟨ω, h4a, h4b, h4c, h4d⟩ :=
    waldspurger2010_lift_tx_ell (Sanity.toyD (F := F)) 1 hss hell Filter.univ_mem
  let : ∀ S : Subgroup ↥(GSpin (Sanity.toyD (F := F)).QW),
      MeasurableSpace ((Sanity.toyD (F := F)).TorusQuot S) := fun _ => borel _
  have : ∀ S : Subgroup ↥(GSpin (Sanity.toyD (F := F)).QW),
      BorelSpace ((Sanity.toyD (F := F)).TorusQuot S) := fun _ => ⟨rfl⟩
  fail_if_success (exfalso; simp_all; done)
  trivial

end GSpinGGP.AxiomRedTeam.GxLiftCheck
