/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.DescentJacobianLocal
import GSpinGGP.Foundations.TorusIntegrability
import GSpinGGP.Literature.Localization
import GSpinGGP.Sanity.AxiomRedTeam.TxUnimodular
import GSpinGGP.Sanity.TxHarmonicAudit
import GSpinGGP.Sanity.Witnesses
import GSpinGGP.TraceFormula.HDescentTop
import GSpinGGP.TraceFormula.HDescentUnimod

/-!
# Checks of `bp_3_2_5_HmodAGH`

The axiom of `Literature/Localization.lean`: Beuzart-Plessis's (3.2.5) at `H̄ = H/A_{G,H}` and `x̄`.
`Hyps d x Ω` collects its hypotheses on `(x, Ω)`, `PreHyps` those other than `hηH`
(`η^{H̄}_x̄ ≠ 0` on `Ω`), and `rhs` is the right side; `axiom_eq` checks that they are the axiom's.

* **Degenerate instances**: `Ω = ∅` (`hyps_empty`, `check_empty`, both sides `0`); `x = 1`,
  `Ω = H(F)` (`hyps_one`).
* **Junk values**: the index is not `0` (`index_ne_zero`); the Jacobian does not depend on the lift
  chosen by `Quotient.out` (`descentJac_central_mul`).
* **Measures**: the conclusion is homogeneous in `μH` and in `μx` (`check_smul_left`,
  `check_smul_right`), as the uniqueness of the quotient measure requires.
* **Hypotheses satisfiable** at every semisimple `x` of every datum, with `diag x ∈ Ω`
  (`exists_hyps`, which uses the axiom `waldspurger_goodNbhd`; `hyps_one` uses none); the measures
  exist there (`isMulRightInvariant_haar_HmodAGH`, `isMulRightInvariant_haar_HxbSub`,
  `exists_isWeilMeasure_HxbSub_haar`).
* **(V) without the axiom**: `x = 1`, on every datum, for every `Ω`, `f` and all measures
  (`check_one`); more generally whenever `diag x` centralizes `H(F)` and `𝔥⁰` (`check_central`).
* **The exponent of the Jacobian** is `+1`: checked on the fibre of `G_m ⋉ F²`
  (`model_fibre_check`).
* **`hηH` is not a consequence of the other hypotheses**
  (`preHyps_and_descentJac_eq_zero`), with an instance: `W` split of dimension `4`, `r = 1`,
  `P(x) = −1` (`split4r1_preHyps_and_descentJac_eq_zero`).
* **Automation probes** at `toyD`, `x = 1`, and on every datum with the hypotheses destructured,
  the first with `bp_3_2_5_HmodAGH` alone (`isMulRightInvariant_haar_HxbSub_one`), the second
  together with `renard_isMulRightInvariant_haar_torusOf` (`automation_probe`,
  `automation_probe_general`): `simp_all` does not prove `False`, and does when the negation of the
  axiom's instance is planted (checked outside the library).

Not covered: the conclusion, proved without the axiom, at an `x` for which `diag x` is not central
in `H(F)`; an index `[Z_{H̄}(x̄)(F) : H̄_x̄(F)]` other than `1`; a nontrivial Jacobian on a GGP
datum.
-/

noncomputable section

open MeasureTheory Topology CliffordAlgebra
open scoped ENNReal

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP.AxiomRedTeam.LocalizationCheck

open GGPData Sanity

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- The hypotheses of `bp_3_2_5_HmodAGH` on `(x, Ω)` other than `hηH`. -/
structure PreHyps (d : GGPData F) (x : ↥(GSpin d.QW)) (Ω : Set ↥d.H) : Prop where
  hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
  hsub : Ω ⊆ (d.HxSub x : Set ↥d.H)
  hopen : IsOpen (Subtype.val ⁻¹' Ω : Set ↥(d.HxSub x))
  hclosed : IsClosed (Subtype.val ⁻¹' Ω : Set ↥(d.HxSub x))
  hAGH : ∀ a ∈ d.AGHinH, ∀ y ∈ Ω, a * y ∈ Ω
  hNx : ∀ y ∈ Ω, ∀ n ∈ d.HxSub x, d.fst (n : ↥d.G) = 1 → y * n ∈ Ω
  hinv : ∀ g : ↥(GSpin d.QW), (∃ c : Fˣ, g * x * g⁻¹ = scalarGSpin d.QW c * x) →
    ∀ y ∈ Ω, ∃ y' ∈ Ω, ∃ c : Fˣ,
      d.fst (y' : ↥d.G) = scalarGSpin d.QW c * (g * d.fst (y : ↥d.G) * g⁻¹)
  hηW : ∀ y ∈ Ω, descentJac (gspin d.QW) (x : (CliffordAlgebra d.QW)ˣ)
    (d.fst (y : ↥d.G) : (CliffordAlgebra d.QW)ˣ) ≠ 0
  hrig : ∀ g : ↥(GSpin d.QW), ∀ y ∈ Ω, ∀ y' ∈ Ω, ∀ c : Fˣ,
    g * d.fst (y : ↥d.G) * g⁻¹ = scalarGSpin d.QW c * d.fst (y' : ↥d.G) →
    ∃ c' : Fˣ, g * x * g⁻¹ = scalarGSpin d.QW c' * x

/-- The hypotheses of `bp_3_2_5_HmodAGH` on `(x, Ω)`. -/
structure Hyps (d : GGPData F) (x : ↥(GSpin d.QW)) (Ω : Set ↥d.H) : Prop
    extends PreHyps d x Ω where
  hηH : ∀ y ∈ Ω, descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit y) ≠ 0

/-- The right side of `bp_3_2_5_HmodAGH`. -/
def rhs (d : GGPData F) (x : ↥(GSpin d.QW)) (Ω : Set ↥d.H) (μx : Measure ↥(d.HxbSub x))
    (m : Measure (CosetSpace (d.HxbSub x).subtype)) (f : d.HmodAGH → ℂ) : ℂ :=
  (((d.HxbSub x).subgroupOf (Subgroup.centralizer {d.xbar x})).index : ℂ)⁻¹ *
    ∫ q, ∫ y : ↥(d.HxbSub x),
      Set.indicator {y : ↥(d.HxbSub x) | ∃ z ∈ Ω, (y : d.HmodAGH) = QuotientGroup.mk z}
        (fun y : ↥(d.HxbSub x) =>
          (descentJac d.lieHZero (d.hUnit (d.diagH x))
              (d.hUnit (Quotient.out (y : d.HmodAGH))) : ℂ) *
            f ((CosetSpace.out (d.HxbSub x).subtype q)⁻¹ * (y : d.HmodAGH) *
              CosetSpace.out (d.HxbSub x).subtype q)) y ∂μx ∂m

/-- `Ω̄^{H̄}`: the conjugates of the image of `Ω` in `H(F)/A_{G,H}(F)`. -/
def sat (d : GGPData F) (Ω : Set ↥d.H) : Set d.HmodAGH :=
  {q | ∃ k : d.HmodAGH, ∃ y ∈ Ω, q = k * QuotientGroup.mk y * k⁻¹}

variable {d : GGPData F} {x : ↥(GSpin d.QW)} {Ω : Set ↥d.H}

/-- The hypotheses hold for `Ω = ∅` and every semisimple `x`. -/
theorem hyps_empty (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    Hyps d x ∅ := by
  refine ⟨⟨hss, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp

/-- **(V)** The conclusion for `Ω = ∅`, for every measure: both sides are `0`. -/
theorem check_empty (μH : Measure d.HmodAGH) (μx : Measure ↥(d.HxbSub x))
    (m : Measure (CosetSpace (d.HxbSub x).subtype)) (f : d.HmodAGH → ℂ)
    (hsupp : Function.support f ⊆ sat d ∅) : ∫ q, f q ∂μH = rhs d x ∅ μx m f := by
  have hf : f = 0 := by
    rw [← Function.support_eq_empty_iff, Set.eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨-, y, hy, -⟩ := hsupp hq
    exact hy
  simp [hf, rhs]

/-- The conclusion for `(μH, μx, m)` gives it for `(c μH, μx, c m)`. -/
theorem check_smul_left {μH : Measure d.HmodAGH} {μx : Measure ↥(d.HxbSub x)}
    {m : Measure (CosetSpace (d.HxbSub x).subtype)} {f : d.HmodAGH → ℂ}
    (h : ∫ q, f q ∂μH = rhs d x Ω μx m f) (c : ℝ≥0∞) :
    ∫ q, f q ∂(c • μH) = rhs d x Ω μx (c • m) f := by
  rw [integral_smul_measure, h, rhs, rhs, integral_smul_measure, mul_smul_comm]

/-- The conclusion for `(μH, μx, m)` gives it for `(μH, c μx, c⁻¹ m)`. -/
theorem check_smul_right {μH : Measure d.HmodAGH} {μx : Measure ↥(d.HxbSub x)}
    {m : Measure (CosetSpace (d.HxbSub x).subtype)} {f : d.HmodAGH → ℂ}
    (h : ∫ q, f q ∂μH = rhs d x Ω μx m f) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    ∫ q, f q ∂μH = rhs d x Ω (c • μx) (c⁻¹ • m) f := by
  have hc' : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hc0, hc⟩
  rw [h, rhs, rhs]
  simp_rw [integral_smul_measure]
  rw [integral_smul, smul_smul, ENNReal.toReal_inv, inv_mul_cancel₀ hc', one_smul]

/-- The index in the coefficient is not the junk value `0`. -/
theorem index_ne_zero : ((d.HxbSub x).subgroupOf (Subgroup.centralizer {d.xbar x})).index ≠ 0 :=
  finiteIndex_HxbSub.index_ne_zero

/-- `η^{H̄}_x̄` is unchanged by `A_{G,H}(F)`: the lift `Quotient.out` in the axiom is harmless. -/
theorem descentJac_central_mul {c : ↥d.H} (hc : c ∈ d.AGHinH) (y : ↥d.H) :
    descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit (c * y)) =
      descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit y) := by
  obtain ⟨t, ht⟩ := exists_eq_diag_scalar_of_mem_AGH (Subgroup.mem_subgroupOf.mp hc)
  have hcomm : ∀ a : d.ambient, ((d.hUnit c : d.ambientˣ) : d.ambient) * a =
      a * ((d.hUnit c : d.ambientˣ) : d.ambient) := fun a => by
    simp only [hUnit, ht]; exact d.diag_scalarGSpin_commute t a
  rw [show d.hUnit (c * y) = d.hUnit c * d.hUnit y by simp [hUnit]]
  exact _root_.GSpinGGP.descentJac_central_mul _ hcomm _ _

/-- **The hypotheses are satisfiable at every semisimple `x` of every datum**, with `diag x ∈ Ω`:
the descent domain `descentDomainH`. -/
theorem exists_hyps (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    ∃ Ω : Set ↥d.H, d.diagH x ∈ Ω ∧ Hyps d x Ω := by
  have hx := isNondeg_fixedSub_of_isSS d.nondeg x hss
  obtain ⟨C, Ω', Ω'', hp, hs, -, hP⟩ :=
    exists_isDiagProductDomain_isDiagSignDomain_isDiagScalarDomain_diag (d := d) (hx := hx) hss
      Filter.univ_mem Filter.univ_mem Filter.univ_mem
  have hg := hp.isGoodDomain
  have hη := hg.descentJac_ne_zero
  exact ⟨d.descentDomainH (d.centProdSet hx Ω' Ω''), mem_descentDomainH_of_mem hp.diag_mem,
    { hss := hss
      hsub := descentDomainH_subset_HxSub hg.commute
      hopen := isOpen_descentDomainH hg
      hclosed := isClosed_descentDomainH hp
      hAGH := fun a ha y hy => mul_mem_descentDomainH (Subgroup.mem_subgroupOf.mp ha) hy
      hNx := fun y hy n hn hn1 => mul_mem_descentDomainH_centProdSet hp hP hy hn hn1
      hinv := fun g hg' y hy => exists_mem_descentDomainH_fst_eq hs.isDiagSignStable g hg' hy
      hηW := fun y hy => descentJac_gspin_ne_zero_of_mem_descentDomainH hη hy
      hrig := fun g y hy y' hy' c e => exists_conj_eq_scalar_mul_of_mem_descentDomainH
        (fun _ h => diag_fst_mem_centProdSet hP h) hp.mem_centralizerModAG g hy hy' c e
      hηH := fun y hy => descentJac_lieHZero_ne_zero_of_mem_descentDomainH hη hy }⟩

/-- If `diag x` is central in `H(F)`, `Ω` is stable under conjugation by `H(F)`. -/
theorem mem_of_conj (h : Hyps d x Ω) (hc : d.HxSub x = ⊤) {z : ↥d.H} (hz : z ∈ Ω) (g : ↥d.H) :
    g * z * g⁻¹ ∈ Ω := by
  have hgx : d.fst (g : ↥d.G) * x * (d.fst (g : ↥d.G))⁻¹ = scalarGSpin d.QW 1 * x := by
    have := mem_HxSub_iff.mp (show g ∈ d.HxSub x by rw [hc]; trivial)
    have := congrArg d.fst this
    rw [map_mul, map_mul, fst_diag] at this
    rw [this, mul_inv_cancel_right, map_one, one_mul]
  obtain ⟨y', hy', c, e⟩ := h.hinv _ ⟨1, hgx⟩ z hz
  set a : ↥d.H := d.diagH (scalarGSpin d.QW c)
  have ha : a ∈ d.AGHinH := Subgroup.mem_subgroupOf.mpr ⟨c, rfl⟩
  have h1 := h.hNx y' hy' (y'⁻¹ * (a * (g * z * g⁻¹))) (by rw [hc]; trivial) (by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, e, a, fst_diag]
    group)
  rw [mul_inv_cancel_left] at h1
  have h2 := h.hAGH a⁻¹ (inv_mem ha) _ h1
  rwa [inv_mul_cancel_left] at h2

/-- For `Hyps d x Ω`, `Ω` is stable under conjugation by `HxSub x`. -/
theorem hyps_conj_HxSub_mem (h : Hyps d x Ω) {y : ↥d.H} (hy : y ∈ Ω) {hx : ↥d.H}
    (hhx : hx ∈ d.HxSub x) :
    hx * y * hx⁻¹ ∈ Ω := by
  have hgx : d.fst (hx : ↥d.G) * x * (d.fst (hx : ↥d.G))⁻¹ = scalarGSpin d.QW 1 * x := by
    have e := congrArg d.fst (mem_HxSub_iff.mp hhx)
    rw [map_mul, map_mul, fst_diag] at e
    rw [e, mul_inv_cancel_right, map_one, one_mul]
  obtain ⟨y', hy', c, e⟩ := h.hinv _ ⟨1, hgx⟩ y hy
  set a : ↥d.H := d.diagH (scalarGSpin d.QW c)
  have ha : a ∈ d.AGHinH := Subgroup.mem_subgroupOf.mpr ⟨c, rfl⟩
  have hconj_mem : hx * y * hx⁻¹ ∈ d.HxSub x :=
    (d.HxSub x).mul_mem ((d.HxSub x).mul_mem hhx (h.hsub hy)) ((d.HxSub x).inv_mem hhx)
  have h1 := h.hNx y' hy' (y'⁻¹ * (a * (hx * y * hx⁻¹)))
    ((d.HxSub x).mul_mem ((d.HxSub x).inv_mem (h.hsub hy'))
      ((d.HxSub x).mul_mem (AGHinH_le_HxSub ha) hconj_mem))
    (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, e, a, fst_diag]
      group)
  rw [mul_inv_cancel_left] at h1
  have h2 := h.hAGH a⁻¹ (inv_mem ha) _ h1
  rwa [inv_mul_cancel_left] at h2

/-- `η = 1` (empty determinant) if `x` centralizes `𝔤`. -/
theorem descentJac_eq_one_of_commute {A : Type*} [Ring A] [Algebra F A] {𝔤 : LieSubalgebra F A}
    {x y : Aˣ} (hL : ∀ Y ∈ 𝔤, (x : A) * Y = Y * x)
    (h : ∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) (hxy : Commute (y : A) x) :
    descentJac 𝔤 x y = 1 := by
  have htop : lieCentralizerIn 𝔤 (x : A) = ⊤ :=
    eq_top_iff.2 fun Y _ => mem_lieCentralizerIn.mpr (hL Y Y.property)
  have : Subsingleton (𝔤.toSubmodule ⧸ lieCentralizerIn 𝔤 (x : A)) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  unfold descentJac
  rw [dite_eq_left_of_eq_true (eq_true ⟨h, hxy⟩), LinearMap.det_eq_one_of_subsingleton, absF_one]

/-- **(V)** The conclusion whenever `diag x` centralizes `H(F)` and `𝔥⁰`, for every `Ω`, every `f`
and all measures, without the axiom. -/
theorem check_central (hc : d.HxSub x = ⊤)
    (hL : ∀ Y ∈ d.lieHZero, ((d.hUnit (d.diagH x) : d.ambientˣ) : d.ambient) * Y =
      Y * (d.hUnit (d.diagH x) : d.ambientˣ)) (h : Hyps d x Ω)
    (μH : Measure d.HmodAGH) [μH.IsHaarMeasure]
    (μx : Measure ↥(d.HxbSub x)) [μx.IsHaarMeasure] [μx.IsMulRightInvariant]
    (m : Measure (CosetSpace (d.HxbSub x).subtype))
    (hm : IsWeilMeasure (d.HxbSub x).subtype μH μx m)
    (f : d.HmodAGH → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hsupp : Function.support f ⊆ sat d Ω) :
    ∫ q, f q ∂μH = rhs d x Ω μx m f := by
  have hS : d.HxbSub x = ⊤ := by
    rw [HxbSub, hc]; exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)
  have hmem : ∀ g : d.HmodAGH, g ∈ d.HxbSub x := fun g => by rw [hS]; trivial
  have hcl : IsClosedEmbedding (d.HxbSub x).subtype := isClosed_HxbSub.isClosedEmbedding_subtypeVal
  have hidx : ((d.HxbSub x).subgroupOf (Subgroup.centralizer {d.xbar x})).index = 1 := by
    rw [hS, Subgroup.top_subgroupOf, Subgroup.index_top]
  -- the integrand: `η = 1` on `Ω̄`, and `f(g⁻¹ y g) = 0` off `Ω̄`
  have hint : ∀ (g : d.HmodAGH) (y : ↥(d.HxbSub x)),
      Set.indicator {y : ↥(d.HxbSub x) | ∃ z ∈ Ω, (y : d.HmodAGH) = QuotientGroup.mk z}
        (fun y : ↥(d.HxbSub x) => (descentJac d.lieHZero (d.hUnit (d.diagH x))
          (d.hUnit (Quotient.out (y : d.HmodAGH))) : ℂ) * f (g⁻¹ * (y : d.HmodAGH) * g)) y =
        f (g⁻¹ * (y : d.HmodAGH) * g) := by
    intro g y
    by_cases hy : y ∈ {y : ↥(d.HxbSub x) | ∃ z ∈ Ω, (y : d.HmodAGH) = QuotientGroup.mk z}
    · rw [Set.indicator_of_mem hy, descentJac_eq_one_of_commute hL (d.conjAd_mem_lieHZero _),
        Complex.ofReal_one, one_mul]
      have := mem_HxSub_iff.mp (show Quotient.out (y : d.HmodAGH) ∈ d.HxSub x by rw [hc]; trivial)
      exact congrArg (fun g : ↥d.G => ((g : d.ambientˣ) : d.ambient)) this
    · rw [Set.indicator_of_notMem hy]
      by_contra hne
      obtain ⟨k, z, hz, e⟩ := hsupp (Function.mem_support.mpr (Ne.symm hne))
      obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (g * k)
      refine hy ⟨w * z * w⁻¹, mem_of_conj h hc hz w, ?_⟩
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hw]
      calc (y : d.HmodAGH) = g * (g⁻¹ * y * g) * g⁻¹ := by group
        _ = _ := by rw [e]; group
  -- the inner integral is the fibre integral of `f`
  have hin : ∀ g : d.HmodAGH, ∫ y : ↥(d.HxbSub x), f (g⁻¹ * (y : d.HmodAGH) * g) ∂μx =
      ∫ y : ↥(d.HxbSub x), f ((d.HxbSub x).subtype y * g) ∂μx := fun g =>
    integral_mul_left_eq_self (μ := μx) (fun y : ↥(d.HxbSub x) => f ((y : d.HmodAGH) * g))
      (⟨g, hmem g⟩⁻¹)
  have hfib : ∀ g : d.HmodAGH, ∫ y : ↥(d.HxbSub x), f ((d.HxbSub x).subtype y * g) ∂μx =
      ∫ y : ↥(d.HxbSub x), f y ∂μx := fun g =>
    integral_mul_right_eq_self (μ := μx) (fun y : ↥(d.HxbSub x) => f y) ⟨g, hmem g⟩
  have : IsFiniteMeasureOnCompacts m :=
    hm.isFiniteMeasureOnCompacts continuous_subtypeVal hcl
  have hsub : Subsingleton (CosetSpace (d.HxbSub x).subtype) := ⟨fun a b => by
    induction a using CosetSpace.ind with | _ a => ?_
    induction b using CosetSpace.ind with | _ b => ?_
    exact (CosetSpace.mk_eq_mk_iff _ _ _).2 ((CosetSpace.rel_iff _ _ _).2
      ⟨⟨b * a⁻¹, hmem _⟩, by simp⟩)⟩
  have : IsFiniteMeasure m := ⟨(Set.subsingleton_univ.isCompact).measure_lt_top⟩
  simp only [rhs, hidx, hint, hin, Nat.cast_one, inv_one, one_mul]
  refine hm.integral_complex f hfc hfs (fun q => ?_) ?_
  · have hcs : HasCompactSupport fun y : ↥(d.HxbSub x) =>
        f ((d.HxbSub x).subtype y * CosetSpace.out _ q) :=
      (hfs.comp_homeomorph (Homeomorph.mulRight (CosetSpace.out (d.HxbSub x).subtype q))
        ).comp_isClosedEmbedding hcl
    exact (hfc.comp (continuous_subtypeVal.mul continuous_const)).integrable_of_hasCompactSupport
      hcs
  · simp only [hfib]
    exact integrable_const _

/-- If `x` centralizes `GSpin(W)(F)` and `gspin(W)`, then `Ω = Z_H(diag x)(F)` satisfies every
hypothesis other than `hηH`. -/
theorem preHyps_HxSub
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hc : ∀ g : ↥(GSpin d.QW), g * x = x * g)
    (hLW : ∀ Y ∈ gspin d.QW, ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y =
      Y * ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)) :
    PreHyps d x (d.HxSub x : Set ↥d.H) := by
  have hcs : ∀ g : ↥(GSpin d.QW), g * x * g⁻¹ = scalarGSpin d.QW 1 * x := fun g => by
    rw [hc, mul_inv_cancel_right, map_one, one_mul]
  have huniv : (Subtype.val ⁻¹' (d.HxSub x : Set ↥d.H) : Set ↥(d.HxSub x)) = Set.univ :=
    Set.eq_univ_of_forall fun y => y.property
  refine ⟨hss, subset_rfl, huniv ▸ isOpen_univ, huniv ▸ isClosed_univ,
    fun a ha y hy => mul_mem (AGHinH_le_HxSub ha) hy,
    fun y hy n hn _ => mul_mem hy hn, fun g _ y hy => ?_, fun y _ => ?_,
    fun g _ _ _ _ _ _ => ⟨1, hcs g⟩⟩
  · have hg : d.diagH g ∈ d.HxSub x := mem_HxSub_iff.mpr (by
      change d.diag g * d.diag x = d.diag x * d.diag g
      rw [← map_mul, hc, map_mul])
    refine ⟨d.diagH g * y * (d.diagH g)⁻¹, mul_mem (mul_mem hg hy) (inv_mem hg), 1, ?_⟩
    simp [fst_diag]
  · rw [descentJac_eq_one_of_commute hLW (fun X hX => conj_mem_gspin d.QW _ hX)]
    · exact one_ne_zero
    · exact congrArg (fun g : ↥(GSpin d.QW) => ((g : (CliffordAlgebra d.QW)ˣ) :
        CliffordAlgebra d.QW)) (hc _)

/-- `Z_H(1) = H`. -/
theorem HxSub_one : d.HxSub 1 = ⊤ := by
  ext h; simp [mem_HxSub_iff]

/-- `diag 1` commutes with everything. -/
theorem commute_diagH_one (Y : d.ambient) :
    ((d.hUnit (d.diagH 1) : d.ambientˣ) : d.ambient) * Y =
      Y * (d.hUnit (d.diagH 1) : d.ambientˣ) := by
  simp [hUnit]

/-- The hypotheses hold at `x = 1`, `Ω = H(F)`, on every datum. -/
theorem hyps_one : Hyps d 1 Set.univ := by
  have h : PreHyps d 1 (d.HxSub 1 : Set ↥d.H) :=
    preHyps_HxSub (isSS_one_W d) (by simp) (by simp)
  rw [HxSub_one] at h
  refine ⟨h, fun y _ => ?_⟩
  rw [descentJac_eq_one_of_commute (fun Y _ => commute_diagH_one Y) (d.conjAd_mem_lieHZero y)]
  · exact one_ne_zero
  · exact (commute_diagH_one _).symm

/-- **(V)** The conclusion at `x = 1`, on every datum, for every `Ω`, `f` and all measures. -/
theorem check_one (h : Hyps d 1 Ω)
    (μH : Measure d.HmodAGH) [μH.IsHaarMeasure]
    (μx : Measure ↥(d.HxbSub 1)) [μx.IsHaarMeasure] [μx.IsMulRightInvariant]
    (m : Measure (CosetSpace (d.HxbSub 1).subtype))
    (hm : IsWeilMeasure (d.HxbSub 1).subtype μH μx m)
    (f : d.HmodAGH → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hsupp : Function.support f ⊆ sat d Ω) :
    ∫ q, f q ∂μH = rhs d 1 Ω μx m f :=
  check_central HxSub_one (fun Y _ => commute_diagH_one Y) h μH μx m hm f hfc hfs hsupp

/-- **The Jacobian enters with exponent `+1`**, checked on `G_m ⋉ F²` with weights `1, −1`: on the
fibre over `a ≠ 1`, `(b₁, b₂) ↦ ((a − 1) b₁, (a⁻¹ − 1) b₂)` is conjugation of `a` by `(b₁, b₂)`, and
`|det(1 − Ad a)| = |(1 − a)(1 − a⁻¹)|` is the factor that makes the two integrals agree. -/
theorem model_fibre_check {a : F} (ha1 : a ≠ 1) [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] (g : F → F → ℂ) :
    ((absF ((1 - a) * (1 - a⁻¹)) : ℝ) : ℂ) *
        ∫ b₁, ∫ b₂, g ((a - 1) * b₁) ((a⁻¹ - 1) * b₂) ∂μ ∂μ =
      ∫ b₁, ∫ b₂, g b₁ b₂ ∂μ ∂μ := by
  have key : ∀ {c : F}, c ≠ 0 → ∀ φ : F → ℂ,
      ∫ b, φ (c * b) ∂μ = (((absF c)⁻¹ : ℝ) : ℂ) * ∫ b, φ b ∂μ := fun {c} hc φ => by
    simpa using integral_comp_smul_absF μ hc φ
  have h1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have h2 : a⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr ha1)
  simp_rw [key h2]
  rw [integral_const_mul, key h1 (fun b₁ => ∫ b₂, g b₁ b₂ ∂μ),
    show (1 - a) * (1 - a⁻¹) = (a - 1) * (a⁻¹ - 1) by ring, absF_mul]
  have e1 : ((absF (a - 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (absF_pos h1).ne'
  have e2 : ((absF (a⁻¹ - 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (absF_pos h2).ne'
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_inv]
  generalize ((absF (a - 1) : ℝ) : ℂ) = A at *
  generalize ((absF (a⁻¹ - 1) : ℝ) : ℂ) = B at *
  generalize ∫ b₁, ∫ b₂, g b₁ b₂ ∂μ ∂μ = I
  field_simp

/-- If `P(x) = −1`, `x` commutes with the even part of `C(W)`. -/
theorem even_commute_of_specP_neg (hx : ∀ v, specP d.QW x v = -v) :
    ∀ y ∈ evenOdd d.QW 0, ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * y =
      y * ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
  set a : CliffordAlgebra d.QW := ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW)
  have hanti : ∀ v, a * ι d.QW v = -(ι d.QW v * a) := fun v => by
    rw [mul_ι_eq_ι_specP_mul, LinearEquiv.coe_toLinearMap, hx, map_neg, neg_mul]
  intro y hy
  induction y, hy using even_induction with
  | algebraMap r => exact (Algebra.commutes r a).symm
  | add y z _ _ hy hz => rw [mul_add, add_mul, hy, hz]
  | ι_mul_ι_mul m₁ m₂ y _ hy =>
    rw [← mul_assoc, ← mul_assoc, hanti, neg_mul, mul_assoc, hanti, mul_neg, neg_neg,
      mul_assoc, mul_assoc, hy, ← mul_assoc, ← mul_assoc]

/-- `Y = [ι z_r, ι w] ∈ 𝔫` does not commute with `diag x`. -/
theorem exists_mem_lieHZero_not_commute (hx : ∀ v, specP d.QW x v = -v) (hr : 0 < d.r)
    {w : Fin d.m → F} (hw : d.QW w ≠ 0) :
    ∃ Y ∈ d.lieHZero, ((d.hUnit (d.diagH x) : d.ambientˣ) : d.ambient) * Y ≠
      Y * (d.hUnit (d.diagH x) : d.ambientˣ) := by
  set z : d.V := d.zV d.r
  set u : d.V := (w, 0)
  have hz : z ∈ flagWt d.flag 1 := by
    rw [IsotropicFlag.flagWt_one]
    exact Submodule.subset_span ⟨⟨0, hr⟩, by simp [z]⟩
  have hY := commutator_ι_mem_flagUnipLie (Q := d.QV) hz (d.inl_mem_flagWt_zero w)
  refine ⟨(0, ι d.QV z * ι d.QV u - ι d.QV u * ι d.QV z), ⟨⟨zero_mem _, hY.1⟩, ?_⟩, fun h => ?_⟩
  · change (ι d.QV z * ι d.QV u - ι d.QV u * ι d.QV z) - CliffordAlgebra.map _ 0 ∈ _
    rw [map_zero, sub_zero]
    exact hY
  have h2 := congrArg Prod.snd h
  change (((d.incl x : ↥(GSpin d.QV)) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) * _ =
    _ * (((d.incl x : ↥(GSpin d.QV)) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) at h2
  set g := d.incl x
  set a : CliffordAlgebra d.QV := ((g : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)
  have hgz : a * ι d.QV z = ι d.QV z * a := by
    rw [mul_ι_eq_ι_specP_mul]; congr 2; exact d.specP_incl_inr x _
  have hgu : a * ι d.QV u = -(ι d.QV u * a) := by
    rw [mul_ι_eq_ι_specP_mul, ← neg_mul, ← map_neg]
    congr 2
    change specP d.QV (d.incl x) (w, 0) = _
    rw [d.specP_incl_inl, hx]
    exact Prod.ext rfl neg_zero.symm
  -- `ι u ι z = -ι z ι u`
  have hpol : QuadraticMap.polar d.QV u z = 0 := by
    simp [QuadraticMap.polar, u, z, zV, GGPData.QV]
  have hzu : ι d.QV u * ι d.QV z = -(ι d.QV z * ι d.QV u) := by
    rw [eq_neg_iff_add_eq_zero, ι_mul_ι_add_swap, hpol, map_zero]
  set Y := ι d.QV z * ι d.QV u - ι d.QV u * ι d.QV z with hYdef
  have hneg : a * Y = -(Y * a) := by
    rw [hYdef, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, hgz, hgu, mul_assoc, hgu, neg_mul,
      mul_assoc _ a, hgz]
    simp only [mul_neg, mul_assoc]; abel
  have hYa : Y * a = 0 := by
    have h3 : Y * a = -(Y * a) := h2.symm.trans hneg
    have h4 : (2 : F) • (Y * a) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h3
    exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  have hY0 : Y = 0 := by
    have := congrArg (· * ((((g : (CliffordAlgebra d.QV)ˣ)⁻¹ : (CliffordAlgebra d.QV)ˣ)) :
      CliffordAlgebra d.QV)) hYa
    simpa [a, mul_assoc] using this
  have hzu0 : ι d.QV z * ι d.QV u = 0 := by
    rw [hYdef, hzu, sub_neg_eq_add, ← two_mul] at hY0
    have h2' : (2 : F) • (ι d.QV z * ι d.QV u) = 0 := by rw [two_smul, ← two_mul]; exact hY0
    exact (smul_eq_zero.1 h2').resolve_left two_ne_zero
  have hz0 : ι d.QV z = 0 := by
    have := congrArg (· * ι d.QV u) hzu0
    simp only [mul_assoc, ι_sq_scalar, zero_mul] at this
    rw [← Algebra.commutes, ← Algebra.smul_def] at this
    refine (smul_eq_zero.1 this).resolve_left ?_
    simpa [u, GGPData.QV] using hw
  have hz1 : z = 0 := (ι_eq_zero_iff _ z).mp hz0
  have := congrFun (congrArg Prod.snd hz1) ⟨2 * d.r, by omega⟩
  simp [z, zV, zvec] at this
  omega

/-- `η^{H̄}_{x̄}(1) = 0` when `x` does not centralize `𝔥⁰`. -/
theorem descentJac_one_eq_zero
    (h : ∃ Y ∈ d.lieHZero, ((d.hUnit (d.diagH x) : d.ambientˣ) : d.ambient) * Y ≠
      Y * (d.hUnit (d.diagH x) : d.ambientˣ)) :
    descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit 1) = 0 := by
  obtain ⟨Y, hY, hne⟩ := h
  by_contra h0
  obtain ⟨hAd, hxy⟩ := descentJac_ne_zero_imp h0
  exact hne ((descentJac_ne_zero_iff hAd hxy).mp h0 Y hY (by simp [hUnit]))

/-- **`hηH` does not follow from the other hypotheses**: for `P(x) = −1`, `x` semisimple, `r > 0`
and `QW ≠ 0`, the set `Ω = Z_H(diag x)(F)` satisfies all the others, contains `1`, and
`η^{H̄}_x̄(1) = 0`. -/
theorem preHyps_and_descentJac_eq_zero
    (hss : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
    (hx : ∀ v, specP d.QW x v = -v) (hr : 0 < d.r) {w : Fin d.m → F} (hw : d.QW w ≠ 0) :
    PreHyps d x (d.HxSub x : Set ↥d.H) ∧ 1 ∈ d.HxSub x ∧
      descentJac d.lieHZero (d.hUnit (d.diagH x)) (d.hUnit 1) = 0 :=
  ⟨preHyps_HxSub hss
    (fun g => Subtype.ext (Units.ext
      (even_commute_of_specP_neg hx _ (mem_evenOdd_zero_of_mem_GSpin g)).symm))
    (fun Y hY => even_commute_of_specP_neg hx Y hY.1),
    one_mem _, descentJac_one_eq_zero (exists_mem_lieHZero_not_commute hx hr hw)⟩

/-- `split4Data` with `r = 1`. -/
abbrev split4r1 : GGPData F := { split4Data with r := 1 }

/-- An instance of `preHyps_and_descentJac_eq_zero`: `W` split of dimension `4`, `r = 1`,
`x = negX`. -/
theorem split4r1_preHyps_and_descentJac_eq_zero :
    PreHyps (split4r1 (F := F)) negX ((split4r1 (F := F)).HxSub negX : Set _) ∧
      1 ∈ (split4r1 (F := F)).HxSub negX ∧
      descentJac (split4r1 (F := F)).lieHZero ((split4r1 (F := F)).hUnit
        ((split4r1 (F := F)).diagH negX)) ((split4r1 (F := F)).hUnit 1) = 0 :=
  preHyps_and_descentJac_eq_zero (d := split4r1) (x := negX) TxUnimodularCheck.isSS_negX
    specP_negX Nat.one_pos (w := ![1, 1, 0, 0]) (by
      change split4Form _ ≠ 0
      simp [split4Form_apply])

/-- The conclusion of `bp_3_2_5_HmodAGH` at `(x, Ω)`, for all measures and all `f`. -/
def Conclusion (d : GGPData F) (x : ↥(GSpin d.QW)) (Ω : Set ↥d.H) : Prop :=
  ∀ (μH : Measure d.HmodAGH) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (μx : Measure ↥(d.HxbSub x)) [μx.IsHaarMeasure] [μx.IsMulRightInvariant]
    (m : Measure (CosetSpace (d.HxbSub x).subtype)),
    IsWeilMeasure (d.HxbSub x).subtype μH μx m → ∀ f : d.HmodAGH → ℂ, Continuous f →
      HasCompactSupport f → Function.support f ⊆ sat d Ω → ∫ q, f q ∂μH = rhs d x Ω μx m f

/-- The axiom is exactly `Hyps d x Ω → Conclusion d x Ω`. -/
theorem axiom_eq (h : Hyps d x Ω) : Conclusion d x Ω :=
  bp_3_2_5_HmodAGH d x h.hss Ω h.hsub h.hopen h.hclosed h.hAGH h.hNx h.hinv h.hηW h.hrig h.hηH

/-- `HxbSub 1` is unimodular without any literature axiom: `torusOf 1` consists of scalars, so
`torusToHxb 1 t = 1`. -/
theorem isMulRightInvariant_haar_HxbSub_one (d : GGPData F) :
    (Measure.haar : Measure ↥(d.HxbSub 1)).IsMulRightInvariant := by
  refine isMulRightInvariant_haar_HxbSub_of_torus (isSS_one_W d) fun t => ?_
  have hP : specP d.QW (t : ↥(GSpin d.QW)) = 1 :=
    LinearEquiv.ext fun v => t.property.2 v (by simp [fixedSub])
  have hker : (t : ↥(GSpin d.QW)) ∈ (specP d.QW).ker := hP
  rw [ker_specP d.nondeg] at hker
  obtain ⟨c, hc⟩ := hker
  have h1 : d.torusToHxb 1 t = 1 :=
    toHxb_eq_one_of_eq_diag_scalar (c := c) (by
      show d.diag (t : ↥(GSpin d.QW)) = d.diag (scalarGSpin d.QW c)
      rw [hc])
  rw [h1, map_one]

/-- **Automation probe** at `toyD`, `x = 1`, `Ω = H(F)`, for every `f` (uses `bp_3_2_5_HmodAGH`
only, not `renard_isMulRightInvariant_haar_torusOf`). -/
theorem automation_probe {F : Type} [NontriviallyNormedField F] [PAdicField F]
    (f : (toyD (F := F)).HmodAGH → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hsupp : Function.support f ⊆ sat (toyD (F := F)) Set.univ) : True := by
  have := (toyD (F := F)).isMulRightInvariant_haar_HmodAGH
  have := isMulRightInvariant_haar_HxbSub_one (toyD (F := F))
  obtain ⟨m, hm⟩ := exists_isWeilMeasure_HxbSub (d := toyD (F := F)) (x := 1) Measure.haar
  have hax := axiom_eq hyps_one Measure.haar Measure.haar m hm f hfc hfs hsupp
  rw [rhs] at hax
  fail_if_success (exfalso; simp_all; done)
  trivial

/-- **Automation probe** on every datum, for every semisimple `x` and all `Ω`, `f` as in
`bp_3_2_5_HmodAGH` (such `Ω` exist, `exists_hyps`), with
`renard_isMulRightInvariant_haar_torusOf`. -/
theorem automation_probe_general (h : Hyps d x Ω)
    (f : d.HmodAGH → ℂ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hsupp : Function.support f ⊆ sat d Ω) : True := by
  have hT := renard_isMulRightInvariant_haar_torusOf d x h.hss
  have := d.isMulRightInvariant_haar_HmodAGH
  have := isMulRightInvariant_haar_HxbSub h.hss
  obtain ⟨m, hm⟩ := exists_isWeilMeasure_HxbSub_haar h.hss
  have hax := axiom_eq h Measure.haar Measure.haar m hm f hfc hfs hsupp
  obtain ⟨⟨hss, hsub, hopen, hclosed, hAGH, hNx, hinv, hηW, hrig⟩, hηH⟩ := h
  rw [rhs] at hax
  fail_if_success (exfalso; simp_all; done)
  trivial

end GSpinGGP.AxiomRedTeam.LocalizationCheck
