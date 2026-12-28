/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CentralQuotientIntegrable
import GSpinGGP.Foundations.LogNormCompact
import GSpinGGP.Foundations.SemidirectHaar
import GSpinGGP.GGP.MirabolicTopology
import GSpinGGP.TraceFormula.XiBase
import GSpinGGP.TraceFormula.XiIntegrable
import GSpinGGP.TraceFormula.XiRestrictH

/-!
# Integrability of `Ξ^G` over `H/A_{G,H}` (Thesis Lemma 8.2.1(i)–(ii))

* `GGPData.lemma_6_5_1_i` (Thesis Lemma 8.2.1(i)): for `r = 0`,
  `∫_{H/A_{G,H}} Ξ^G(h) e^{ε σ(h)} dh < ∞` for some `ε > 0`;
* `GGPData.lemma_6_5_1_ii` (Thesis Lemma 8.2.1(ii)): `∫_{H/A_{G,H}} Ξ^G(h) σ(h)^{-d₀} dh < ∞` for
  some `d₀ > 0`.

**Proof** (Beuzart-Plessis, Astérisque 418, proof of Lemma 6.5.1; Waldspurger 2012, Lemme 4.9).
1. `H = GSpin(W) ⋉ N`: Haar measure on `H` is the product (`exists_lintegral_H`), and a function
   invariant under `A_{G,H}` is integrable on `H/A_{G,H}` against `σ_{A_{G,H}\G}^{-D}` as soon as it
   is integrable on `H` against `σ_G^{-D}` (`integrable_HmodAGH_of_integrable_H`).
2. `∫_{GSpin(W)} Ξ^G(w, 1)² σ(w)^{-D} dw < ∞` for some `D`, from the convergence of `∫_G Ξ² σ^{-D}`
   (`exists_lintegral_xiHC_pair_one_lt_top`).
3. For `r = 0`, `Ξ^G(h, h) ≤ C Ξ^G(h, 1)² e^{-ε σ(h)}` (`exists_xiHC_diag_le_sq`); this gives (i).
4. In general let `G₀ = GSpin(W) × GSpin(V₀)`.  The integral of `Ξ^G` over `N` is at most
   `C Ξ^{G₀}(a) σ(a)^{-D}` for `a ∈ GSpin(W)` (`exists_lintegral_N_xiHC_le`), and 2 and 3 for `G₀`
   give (ii).

Non-archimedean, because the estimates of `Ξ` it rests on are; both statements have the same form
over `ℝ` and `ℂ`, where the proof needs the archimedean estimates of `Ξ`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal Topology

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

instance secondCountableTopology_GSpin_QW : SecondCountableTopology (GSpin d.QW) :=
  subgroup_secondCountableTopology F _ _

instance locallyCompactSpace_N : LocallyCompactSpace ↥d.N :=
  (isClosed_flagUnip d.flag).locallyCompactSpace

instance secondCountableTopology_N : SecondCountableTopology ↥d.N :=
  TopologicalSpace.Subtype.secondCountableTopology (d.N : Set (GSpin d.QV))

/-! ## 1. Haar measure on `H = GSpin(W) ⋉ N` -/

/-- `N → H`, `n ↦ (1, n)`. -/
def inrToH : ↥d.N →* ↥d.H :=
  (d.inr.comp d.N.subtype).codRestrict d.H fun n => d.inr_mem_H n.2

theorem diagToH_mul_inrToH (h : ↥d.H) :
    d.diagToH (d.fst h) * d.inrToH ⟨d.nPart h, h.2⟩ = h := by
  apply Subtype.ext
  apply d.G_ext
  · exact (map_mul d.fst _ _).trans (mul_one _)
  · exact (map_mul d.snd _ _).trans (mul_inv_cancel_left _ _)

/-- `GSpin(W) × N ≃ H`, `(a, n) ↦ (a, a n)`, is a homeomorphism. -/
def prodHomeoH : (GSpin d.QW × ↥d.N) ≃ₜ ↥d.H where
  toFun p := d.diagToH p.1 * d.inrToH p.2
  invFun h := (d.fst h, ⟨d.nPart h, h.2⟩)
  left_inv p := by
    have h1 : d.fst ((d.diagToH p.1 * d.inrToH p.2 : ↥d.H) : ↥d.G) = p.1 :=
      (map_mul d.fst _ _).trans (mul_one _)
    refine Prod.ext h1 (Subtype.ext ?_)
    change (d.incl (d.fst _))⁻¹ * d.snd _ = _
    rw [h1]
    exact (congrArg (_ * ·) (map_mul d.snd _ _)).trans (inv_mul_cancel_left _ _)
  right_inv := d.diagToH_mul_inrToH
  continuous_toFun := (((continuous_diag d).subtype_mk _).comp _root_.continuous_fst).mul
    (((d.continuous_inr.comp continuous_subtypeVal).subtype_mk _).comp _root_.continuous_snd)
  continuous_invFun := (d.continuous_fst.comp continuous_subtypeVal).prodMk
    ((d.continuous_nPart_GSpin.comp continuous_subtypeVal).subtype_mk _)

/-- **Integration over `H = GSpin(W) ⋉ N`**: `∫_H f(h) dh = c ∫_{GSpin(W)} ∫_N f(a n) dn da`. -/
theorem exists_lintegral_H : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ f : ↥d.H → ℝ≥0∞, Measurable f →
    ∫⁻ h, f h ∂Measure.haar =
      c * ∫⁻ a : GSpin d.QW, ∫⁻ n : ↥d.N, f (d.diagToH a * d.inrToH n)
        ∂Measure.haar ∂Measure.haar :=
  exists_lintegral_eq_lintegral_prod d.diagToH d.inrToH ((continuous_diag d).subtype_mk _)
    d.prodHomeoH (fun _ _ => rfl) fun a n => by
      set h := d.inrToH n * d.diagToH a
      have h1 : d.fst h = a := (map_mul d.fst _ _).trans (one_mul _)
      exact ⟨⟨d.nPart h, h.2⟩, by rw [← h1]; exact (d.diagToH_mul_inrToH h).symm⟩

/-- **`H` is unimodular**: `H/A_{G,H}` is, and `A_{G,H}` is central. -/
theorem isMulRightInvariant_haar_H : (Measure.haar : Measure ↥d.H).IsMulRightInvariant := by
  have := d.isMulRightInvariant_haar_HmodAGH
  refine Measure.isMulRightInvariant_haar_of_modularCharacter_eq_one fun h => ?_
  rw [(TopologicalGroup.IsSES.ofClosedSubgroup d.AGHinH d.isClosed_AGHinH
    ).modularCharacter_eq_of_commute
    (b := h) fun a => Subtype.ext (Subgroup.mem_center_iff.mp (d.AGH_le_center a.2) h).symm]
  exact Measure.modularCharacter_eq_one_of_isMulRightInvariant Measure.haar _

theorem AGHinH_le_center : d.AGHinH ≤ Subgroup.center ↥d.H := fun _ hs =>
  Subgroup.mem_center_iff.2 fun h =>
    Subtype.ext (Subgroup.mem_center_iff.mp (d.AGH_le_center hs) h)

/-- `σ_G` restricted to `H` is a log-norm. -/
theorem isLogNorm_logNormG_H : IsLogNorm fun h : ↥d.H => d.logNormG h where
  one_le h := d.one_le_logNormG h
  mul_le g h := d.logNormG_mul_le g h
  inv_eq h := d.logNormG_inv h
  bddAbove_image K hK := by
    have := d.isLogNorm_logNormG.bddAbove_image _ (hK.image continuous_subtypeVal)
    rwa [Set.image_image] at this

/-- On `H`, `σ_{A_{G,H}\G}` is the infimum of `σ_G` along `A_{G,H}`, taken in `H`. -/
theorem infLeft_AGHinH (h : ↥d.H) :
    infLeft (fun h : ↥d.H => d.logNormG h) d.AGHinH h = d.logNormMod h :=
  (Subgroup.subgroupOfEquivOfLe d.AGH_le_H).toEquiv.iInf_congr fun _ => rfl

/-- **From `H` to `H/A_{G,H}`**: for `ξ ≥ 0` continuous and `A_{G,H}`-invariant, if
`ξ σ_G^{-D}` is integrable on `H`, then `ξ σ_{A_{G,H}\G}^{-D}` is integrable on `H/A_{G,H}`. -/
theorem integrable_HmodAGH_of_integrable_H {ξ : ↥d.H → ℝ} (hξc : Continuous ξ) (hξ0 : ∀ h, 0 ≤ ξ h)
    (hξA : ∀ s ∈ d.AGHinH, ∀ h, ξ (s * h) = ξ h) (D : ℕ)
    (hint : Integrable (fun h : ↥d.H => ξ h * (d.logNormG h ^ D)⁻¹) Measure.haar) :
    Integrable (fun q : d.HmodAGH =>
      ξ (Quotient.out q) * (d.logNormMod (Quotient.out q : ↥d.H) ^ D)⁻¹) Measure.haar := by
  have := d.isMulRightInvariant_haar_H
  have key := integrable_quotient_of_integrable_central d.AGHinH d.isClosed_AGHinH
    d.AGHinH_le_center hξc hξ0 hξA d.isLogNorm_logNormG_H
    (d.continuous_logNormG.comp continuous_subtypeVal) D hint
  simpa only [d.infLeft_AGHinH] using key

theorem xiHC_nonneg (IW : d.IwasawaDatum) (g : ↥d.G) : 0 ≤ IW.xiHC g :=
  IW.toIwasawaDecomp.xi_nonneg g

/-- `Ξ^G` is invariant under `A_{G,H}`. -/
theorem xiHC_AGHinH_mul (IW : d.IwasawaDatum) {s : ↥d.H} (hs : s ∈ d.AGHinH) (h : ↥d.H) :
    IW.xiHC ((s * h : ↥d.H) : ↥d.G) = IW.xiHC h := by
  obtain ⟨c, hc⟩ := hs
  refine IW.xiHC_scalars_mul (z := (s : ↥d.G)) ⟨(c, c), ?_⟩ h
  exact (d.G_ext rfl (d.incl_scalarGSpin c)).symm.trans hc

/-- `Ξ^G` is measurable on `H/A_{G,H}`. -/
theorem measurable_xiHC_out (IW : d.IwasawaDatum) :
    Measurable fun q : d.HmodAGH => IW.xiHC (Quotient.out q : ↥d.H) :=
  (continuous_comp_out_of_invariant d.AGHinH
    (f := fun h : ↥d.H => IW.xiHC h)
    (IW.toIwasawaDecomp.continuous_xi.comp continuous_subtypeVal) fun g s hs => by
      have h : g * s = s * g :=
        Subtype.ext (Subgroup.mem_center_iff.mp (d.AGH_le_center hs) g)
      rw [h]; exact d.xiHC_AGHinH_mul IW hs g).measurable

/-- `σ_{A_{G,H}\G}` is measurable on `H/A_{G,H}`. -/
theorem measurable_logNormMod_out :
    Measurable fun q : d.HmodAGH => d.logNormMod (Quotient.out q : ↥d.H) := by
  have h := measurable_infLeft_out d.AGHinH d.AGHinH_le_center d.isLogNorm_logNormG_H
    (d.continuous_logNormG.comp continuous_subtypeVal)
  simpa only [d.infLeft_AGHinH] using h

/-! ## 2. `Ξ^G(w, 1)²` over `GSpin(W)` -/

/-- **`Ξ^G(w, 1)² σ_G(w, w)^{-D}` is integrable over `GSpin(W)` for some `D`**: integrate the
integrable function `Ξ^G(g)² σ_G(g)^{-D}` over `GSpin(W) × B`, `B` a compact neighbourhood of `1` in
`GSpin(V)`. -/
theorem exists_lintegral_xiHC_pair_one_lt_top (IW : d.IwasawaDatum) :
    ∃ D : ℕ, ∫⁻ w : GSpin d.QW,
      ENNReal.ofReal (IW.xiHC (d.pair (w, 1)) ^ 2 * (d.logNormG (d.diag w) ^ D)⁻¹)
        ∂Measure.haar < ⊤ := by
  obtain ⟨D, hD⟩ := IW.exists_integrable_xiHC_sq_mul_logNormG_inv_pow
  set f : ↥d.G → ℝ := fun g => IW.xiHC g ^ 2 * (d.logNormG g ^ D)⁻¹
  have hf0 : ∀ g, 0 ≤ f g := fun g =>
    mul_nonneg (sq_nonneg _) (inv_nonneg.2 (pow_nonneg (d.isLogNorm_logNormG.nonneg g) D))
  have hfc : Continuous f := (IW.toIwasawaDecomp.continuous_xi.pow 2).mul
    ((d.continuous_logNormG.pow D).inv₀ fun g =>
      (pow_pos (zero_lt_one.trans_le (d.one_le_logNormG g)) D).ne')
  have hpc : ∀ w : GSpin d.QW, Continuous fun v : GSpin d.QV => d.pair (w, v) := fun w =>
    d.continuous_pair.comp (continuous_const.prodMk continuous_id)
  obtain ⟨c, hc0, -, hc⟩ := exists_lintegral_eq_lintegral_prod
    (d.pair.comp (MonoidHom.inl (GSpin d.QW) (GSpin d.QV)))
    (d.pair.comp (MonoidHom.inr (GSpin d.QW) (GSpin d.QV)))
    (d.continuous_pair.comp (continuous_id.prodMk continuous_const)) d.pairEquiv.toHomeomorph
    (fun w v => by
      change d.pair (w, v) = d.pair (w, 1) * d.pair (1, v)
      rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul])
    (fun w v => ⟨v, by
      change d.pair (1, v) * d.pair (w, 1) = d.pair (w, 1) * d.pair (1, v)
      rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul, mul_one,
        one_mul]⟩)
  have hfin : ∫⁻ w : GSpin d.QW, ∫⁻ v : GSpin d.QV, ENNReal.ofReal (f (d.pair (w, v)))
      ∂Measure.haar ∂Measure.haar < ⊤ := by
    have h1 := hD.lintegral_lt_top
    rw [hc _ hfc.measurable.ennreal_ofReal] at h1
    refine (lt_of_eq_of_lt ?_ (ENNReal.lt_top_of_mul_ne_top_right h1.ne hc0))
    refine lintegral_congr fun w => lintegral_congr fun v => ?_
    change _ = ENNReal.ofReal (f (d.pair (w, 1) * d.pair (1, v)))
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  -- the pointwise comparison for `v ∈ B`
  obtain ⟨B, hBc, hB1⟩ := exists_compact_mem_nhds (1 : GSpin d.QV)
  obtain ⟨C₁, hC₁, h₁⟩ := IW.toIwasawaDecomp.exists_xi_mul_le (hBc.inv.image (hpc 1))
  obtain ⟨C₂, hC₂, h₂⟩ := d.isLogNorm_logNormG.exists_mul_le_add (hBc.image (hpc 1))
  obtain ⟨C₃, hC₃, h₃⟩ := exists_logNorm_le_of_affine (F := F)
    (LinearMap.inl F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV) ∘ₗ
      LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) ((0, 1) : d.ambient)
  have hσ : ∀ w, d.logNormG (d.pair (w, 1)) ≤ C₃ * d.logNormG (d.diag w) := fun w =>
    h₃ d.G d.G _ _ (Prod.ext (add_zero _).symm (zero_add _).symm)
      (Prod.ext (add_zero _).symm (zero_add _).symm)
  set M := C₁ ^ 2 * ((1 + C₂) * C₃) ^ D
  have hM : 0 < M := by positivity
  have hpt : ∀ (w : GSpin d.QW), ∀ v ∈ B,
      IW.xiHC (d.pair (w, 1)) ^ 2 * (d.logNormG (d.diag w) ^ D)⁻¹ ≤ M * f (d.pair (w, v)) := by
    intro w v hv
    have h4 : IW.xiHC (d.pair (w, 1)) ≤ C₁ * IW.xiHC (d.pair (w, v)) := by
      have := h₁ (d.pair (w, v)) _ (Set.mem_image_of_mem _ (Set.inv_mem_inv.2 hv))
      rwa [← map_mul, Prod.mk_mul_mk, mul_one, mul_inv_cancel] at this
    have h5 : d.logNormG (d.pair (w, v)) ≤ (1 + C₂) * C₃ * d.logNormG (d.diag w) := by
      have := (h₂ (d.pair (w, 1)) _ (Set.mem_image_of_mem _ hv)).1
      rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul] at this
      have h6 := d.one_le_logNormG (d.pair (w, 1))
      have h7 := hσ w
      calc _ ≤ (1 + C₂) * d.logNormG (d.pair (w, 1)) := by nlinarith
        _ ≤ (1 + C₂) * (C₃ * d.logNormG (d.diag w)) := by gcongr
        _ = _ := by ring
    have h8 := d.one_le_logNormG (d.pair (w, v))
    have h9 := d.one_le_logNormG (d.diag w)
    have h10 : (d.logNormG (d.diag w) ^ D)⁻¹ ≤
        ((1 + C₂) * C₃) ^ D * (d.logNormG (d.pair (w, v)) ^ D)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (by positivity), mul_right_comm, ← div_eq_mul_inv,
        one_le_div (by positivity), ← mul_pow]
      gcongr
    calc _ ≤ (C₁ * IW.xiHC (d.pair (w, v))) ^ 2 *
          (((1 + C₂) * C₃) ^ D * (d.logNormG (d.pair (w, v)) ^ D)⁻¹) := by
          gcongr; exact IW.toIwasawaDecomp.xi_nonneg _
      _ = _ := by ring
  -- integrate over `GSpin(W) × B`
  have hB0 : (Measure.haar : Measure (GSpin d.QV)) B ≠ 0 :=
    (Measure.measure_pos_of_mem_nhds _ hB1).ne'
  refine ⟨D, ?_⟩
  have hle : (∫⁻ w : GSpin d.QW,
      ENNReal.ofReal (IW.xiHC (d.pair (w, 1)) ^ 2 * (d.logNormG (d.diag w) ^ D)⁻¹)
        ∂Measure.haar) * (Measure.haar : Measure (GSpin d.QV)) B ≤
      ENNReal.ofReal M * ∫⁻ w : GSpin d.QW, ∫⁻ v : GSpin d.QV, ENNReal.ofReal (f (d.pair (w, v)))
        ∂Measure.haar ∂Measure.haar := by
    rw [← lintegral_mul_const' _ _ hBc.measure_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_const]
    refine (setLIntegral_mono' hBc.measurableSet fun v hv => ?_).trans
      (setLIntegral_le_lintegral B _)
    rw [← ENNReal.ofReal_mul hM.le]
    exact ENNReal.ofReal_le_ofReal (hpt w v hv)
  exact ENNReal.lt_top_of_mul_ne_top_left
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)).ne hB0

/-! ## 3. Thesis Lemma 8.2.1(i): `r = 0` -/

/-- For `r = 0`, `N = 1`. -/
theorem eq_one_of_mem_N_of_r_eq_zero (hr : d.r = 0) (n : ↥d.N) : n = 1 :=
  Subtype.ext (eq_one_of_specP_eq_one d.nondeg_QV (d.specP_eq_one_of_mem_N hr n.2) n.2.2.2.2)

/-- For `r = 0`, `Ξ^G(h_W, 1)² σ_{A_{G,H}\G}(h)^{-D}` is integrable on `H/A_{G,H}` for some `D`. -/
theorem exists_integrable_xiHC_fst_sq (hr : d.r = 0) (IW : d.IwasawaDatum) :
    ∃ D : ℕ, Integrable (fun q : d.HmodAGH =>
      IW.xiHC (d.pair (d.fst (Quotient.out q : ↥d.H), 1)) ^ 2 *
        (d.logNormMod (Quotient.out q : ↥d.H) ^ D)⁻¹) Measure.haar := by
  obtain ⟨D, hD⟩ := d.exists_lintegral_xiHC_pair_one_lt_top IW
  have hcont : Continuous fun h : ↥d.H => IW.xiHC (d.pair (d.fst h, 1)) ^ 2 :=
    (IW.toIwasawaDecomp.continuous_xi.comp (d.continuous_pair.comp
      ((d.continuous_fst.comp continuous_subtypeVal).prodMk continuous_const))).pow 2
  have hcσ : Continuous fun h : ↥d.H => (d.logNormG h ^ D)⁻¹ :=
    ((d.continuous_logNormG.comp continuous_subtypeVal).pow D).inv₀ fun h =>
      (pow_pos (zero_lt_one.trans_le (d.one_le_logNormG h)) D).ne'
  have h0 : ∀ h : ↥d.H, 0 ≤ IW.xiHC (d.pair (d.fst h, 1)) ^ 2 * (d.logNormG h ^ D)⁻¹ := fun h =>
    mul_nonneg (sq_nonneg _) (inv_nonneg.2 (pow_nonneg (d.isLogNorm_logNormG.nonneg _) D))
  refine ⟨D, d.integrable_HmodAGH_of_integrable_H hcont (fun h => sq_nonneg _) ?_ D
    ⟨(hcont.mul hcσ).aestronglyMeasurable, ?_⟩⟩
  · rintro s ⟨c, hc⟩ h
    have h1 : d.pair (d.fst ((s * h : ↥d.H) : ↥d.G), 1) =
        d.scalarPair c 1 * d.pair (d.fst h, 1) := by
      have h2 : d.fst ((s * h : ↥d.H) : ↥d.G) = scalarGSpin d.QW c * d.fst h :=
        (map_mul d.fst _ _).trans (congrArg (· * _) (congrArg d.fst hc).symm)
      rw [h2, scalarPair, ← map_mul, Prod.mk_mul_mk, map_one, one_mul]
    rw [h1, IW.xiHC_scalars_mul (d.scalarPair_mem_scalars c 1)]
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall h0)]
    obtain ⟨c, -, hc, hH⟩ := d.exists_lintegral_H
    refine (hH _ (hcont.mul hcσ).measurable.ennreal_ofReal).trans_lt ?_
    refine ENNReal.mul_lt_top hc.lt_top ?_
    have : Subsingleton ↥d.N :=
      ⟨fun a b => (d.eq_one_of_mem_N_of_r_eq_zero hr a).trans
        (d.eq_one_of_mem_N_of_r_eq_zero hr b).symm⟩
    have h2 : ∀ a : GSpin d.QW, ∫⁻ n : ↥d.N, ENNReal.ofReal
        (IW.xiHC (d.pair (d.fst ((d.diagToH a * d.inrToH n : ↥d.H) : ↥d.G), 1)) ^ 2 *
          (d.logNormG ((d.diagToH a * d.inrToH n : ↥d.H) : ↥d.G) ^ D)⁻¹) ∂Measure.haar =
        ENNReal.ofReal (IW.xiHC (d.pair (a, 1)) ^ 2 * (d.logNormG (d.diag a) ^ D)⁻¹) *
          (Measure.haar : Measure ↥d.N) Set.univ := fun a => by
      rw [← lintegral_const]
      refine lintegral_congr fun n => ?_
      rw [d.eq_one_of_mem_N_of_r_eq_zero hr n, map_one, mul_one]
      rfl
    refine (lintegral_congr h2).trans_lt ?_
    rw [lintegral_mul_const' _ _ (isCompact_univ.measure_ne_top)]
    exact ENNReal.mul_lt_top hD isCompact_univ.measure_lt_top

/-- An exponential of a log-norm dominates its powers. -/
private theorem exists_exp_neg_le_inv_pow {ε : ℝ} (hε : 0 < ε) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Real.exp (-(ε * x)) ≤ C * (x ^ D)⁻¹ := by
  refine ⟨D.factorial / ε ^ D, by positivity, fun x hx => ?_⟩
  have h := Real.pow_div_factorial_le_exp (ε * x) (by positivity) D
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  refine le_of_eq_of_le ?_ h
  rw [mul_pow]; field_simp

/-- **Thesis Lemma 8.2.1(i)** (adapted from BP Lemma 6.5.1(i) and
Waldspurger 2012 Lemma 4.9): there is `ε > 0` with
`∫_{H₀(F)/A_{G,H}(F)} Ξ^{G₀}(h₀) e^{ε σ(h₀)} dh₀ < ∞`.

Here `G₀ = GSpin(W) × GSpin(V₀)`, `H₀ = GSpin(W)`: these are `G`, `H` for a datum with `r = 0`,
so the lemma is stated for `d` with `d.r = 0` (no loss of generality, `d` being arbitrary).
This differs from Thesis Lemma 8.2.1(i), which integrates over `H₀(F)/A_{H₀}(F)`: when `W` is a
hyperbolic plane, `A_{H₀} = H₀ = GSpin(W)` (a split torus) is strictly bigger than
`A_{G,H} = A_{G₀,H₀}` (the scalars), and the integrand is not `A_{H₀}(F)`-invariant; the quotient
here is by `A_{G,H}`, which is also what Lemma 8.2.1(ii) needs (`H/A_{G,H} = H₀/A_{G,H} × N`).
In all other cases `A_{H₀} = A_{G,H}`.

Non-archimedean proof; the statement has the same form over `ℝ` and `ℂ`. -/
theorem lemma_6_5_1_i (hr : d.r = 0) (IW : d.IwasawaDatum) :
    ∃ ε : ℝ, 0 < ε ∧ Integrable (fun q : d.HmodAGH =>
      IW.xiHC (Quotient.out q : ↥d.H) * Real.exp (ε * d.logNormMod (Quotient.out q : ↥d.H)))
      Measure.haar := by
  obtain ⟨C, ε, hC, hε, hle⟩ := exists_xiHC_diag_le_sq hr IW
  obtain ⟨D, hD⟩ := d.exists_integrable_xiHC_fst_sq hr IW
  obtain ⟨C', hC', hexp⟩ := exists_exp_neg_le_inv_pow (half_pos hε) D
  refine ⟨ε / 2, half_pos hε, (hD.const_mul (C * C')).mono' ?_ (.of_forall fun q => ?_)⟩
  · exact ((d.measurable_xiHC_out IW).mul
      ((d.measurable_logNormMod_out.const_mul _).exp)).aestronglyMeasurable
  · set h : ↥d.H := Quotient.out q
    have h1 : (h : ↥d.G) = d.diag (d.fst h) := by
      have h2 := congrArg (Subtype.val : ↥d.H → ↥d.G) (d.diagToH_mul_inrToH h)
      rw [d.eq_one_of_mem_N_of_r_eq_zero hr ⟨d.nPart h, h.2⟩, map_one, mul_one] at h2
      exact h2.symm
    have hx := d.isLogNorm_logNormMod.one_le (h : ↥d.G)
    have h3 := hle (d.fst h)
    rw [← h1] at h3
    rw [Real.norm_of_nonneg (mul_nonneg (d.xiHC_nonneg IW _) (Real.exp_pos _).le)]
    set x := d.logNormMod (h : ↥d.G)
    set y := IW.xiHC (d.pair (d.fst h, 1)) ^ 2
    have hy : 0 ≤ y := sq_nonneg _
    calc IW.xiHC h * Real.exp (ε / 2 * x)
        ≤ C * y * Real.exp (-(ε * x)) * Real.exp (ε / 2 * x) := by gcongr
      _ = C * y * Real.exp (-(ε / 2 * x)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ C * y * (C' * (x ^ D)⁻¹) := by gcongr; exact hexp x hx
      _ = _ := by ring

/-! ## 4. Thesis Lemma 8.2.1(ii) -/

/-- `N ≃ U`, the unipotent radical of `P = GSpin(W) × P_V`. -/
def equivU : ↥d.N ≃ₜ* ↥d.flagLeviZ.U where
  toFun n := ⟨d.inr n, one_mem (flagUnip (IsotropicFlag.bot d.QW)), n.2⟩
  invFun u := ⟨d.snd u, u.2.2⟩
  left_inv _ := rfl
  right_inv u := by
    have h1 : d.fst (u : ↥d.G) = 1 := by
      have h2 := u.2.1
      refine eq_one_of_specP_eq_one d.nondeg (LinearEquiv.ext fun v => ?_) h2.2.2.2
      have h3 := h2.2.2.1 v (by
        change v ∈ (bform d.QW).orthogonal ⊥
        rw [LinearMap.BilinForm.orthogonal_bot]; trivial)
      exact sub_eq_zero.1 ((Submodule.mem_bot F).1 h3)
    exact Subtype.ext (d.G_ext h1.symm rfl)
  map_mul' a b := Subtype.ext (map_mul d.inr _ _)
  continuous_toFun := (d.continuous_inr.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (d.continuous_snd.comp continuous_subtypeVal).subtype_mk _

/-- **The integral of `Ξ^G` over `N`** (BP, proof of Lemma 6.5.1(ii); Waldspurger 2003, Lemme
II.4.3): with the datum `G₀ ⊇ H₀` of `(W, V₀)`, for every `D` there is `D'` with
`∫_N Ξ^G(a n) σ_G(a n)^{-D'} dn ≤ C Ξ^{G₀}(a) σ_G(a)^{-D}` for `a ∈ GSpin(W)`. -/
theorem exists_lintegral_N_xiHC_le (IW : d.IwasawaDatum) (IW₀ : d.base.IwasawaDatum) (D : ℕ) :
    ∃ (D' : ℕ) (C : ℝ), 0 < C ∧ ∀ a : GSpin d.QW,
      ∫⁻ n : ↥d.N, ENNReal.ofReal
        (IW.xiHC (d.diag a * d.inr n) * (d.logNormG (d.diag a * d.inr n) ^ D')⁻¹) ∂Measure.haar ≤
      ENNReal.ofReal (C * (IW₀.xiHC (d.base.diag a) * (d.logNormG (d.diag a) ^ D)⁻¹)) := by
  -- Step 1: compatible minimal parabolic subgroups of `G` and `G₀`
  obtain ⟨Fl, hFl⟩ := IsotropicFlag.exists_isFull d.base.QV
  obtain ⟨W', e, f, hF, hW', -⟩ := exists_hypFrame_of_isFull d.base.nondeg_QV hFl
  obtain ⟨I, hIW, hIV⟩ := exists_iwasawaDatum_of_isFull (d := d) IW.fullW
    ((isHypFrame_joint (d := d) hF).isFull_flag d.nondeg_QV
      (anisotropic_joint (d := d) hF hW'))
  obtain ⟨I₀, h₀W, h₀V⟩ := exists_iwasawaDatum_of_isFull (d := d.base) IW.fullW
    (hF.isFull_flag d.base.nondeg_QV hW')
  have hP : I.P0 = jointP (d := d) hF IW.FW := congrArg₂ d.whittB hIW hIV
  have hP₀ : I₀.P0 = baseP (d := d) hF IW.FW := congrArg₂ d.base.whittB h₀W h₀V
  obtain ⟨_, C₁, _, hC₁, h₁⟩ := IW.exists_xiHC_equiv_of_isFull I
  obtain ⟨_, C₂, _, hC₂, h₂⟩ := I₀.exists_xiHC_equiv_of_isFull IW₀
  -- Step 2: descent to the Levi subgroup, and from it to `G₀`
  have hle : I.P0 ≤ d.flagLeviZ.opp.P := hP ▸ jointP_le (d := d) hF IW.FW
  have hIM : ∃ IM : IwasawaPair ↥d.flagLeviZ.M, IM.P = I.P0.subgroupOf d.flagLeviZ.M := by
    have h : ∃ IM : IwasawaPair ↥d.flagLeviZ.opp.M,
        IM.P = I.P0.subgroupOf d.flagLeviZ.opp.M := by
      obtain ⟨J, IM, hJ, hIM, -⟩ :=
        d.flagLeviZ.opp.exists_compatible_iwasawaPairs I.FW I.FV I.fullW I.fullV hle
      exact ⟨IM, by rw [hIM, hJ]⟩
    rwa [d.flagLeviZ.opp_M] at h
  obtain ⟨IM, hIM⟩ := hIM
  obtain ⟨D', C₃, hC₃, h₃⟩ := d.flagLeviZ.exists_integral_U_xiHC_le I hle IM hIM D
  obtain ⟨C₄, hC₄, h₄⟩ := d.exists_xi_baseToM_le hF IW.FW IM (hIM.trans (by rw [hP]))
    I₀.toIwasawaDecomp hP₀
  -- Step 3: Haar measure on `N ≃ U`
  have hmap : (Measure.map d.equivU (Measure.haar : Measure ↥d.N)).IsHaarMeasure :=
    d.equivU.isHaarMeasure_map _
  have : SecondCountableTopology ↥d.flagLeviZ.U :=
    d.equivU.symm.toHomeomorph.secondCountableTopology
  let κ := Measure.haarScalarFactor
    (Measure.map d.equivU (Measure.haar : Measure ↥d.N)) Measure.haar
  have hκ : (0 : ℝ) < κ := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hκ' : Measure.map d.equivU (Measure.haar : Measure ↥d.N) = κ • Measure.haar :=
    Measure.isMulLeftInvariant_eq_smul _ _
  refine ⟨D', C₁ * (κ * (C₃ * (C₄ * C₂))), by positivity, fun a => ?_⟩
  set m : ↥d.G := d.diag a
  let F' : ↥d.G → ℝ := fun g => I.xiHC g * (d.logNormG g ^ D')⁻¹
  have hσ : ∀ g D, 0 ≤ (d.logNormG g ^ D)⁻¹ := fun g D =>
    inv_nonneg.2 (pow_nonneg (d.isLogNorm_logNormG.nonneg g) D)
  have hF0 : ∀ g, 0 ≤ F' g := fun g => mul_nonneg (I.toIwasawaDecomp.xi_nonneg g) (hσ g D')
  have hFc : Continuous F' := I.toIwasawaDecomp.continuous_xi.mul
    ((d.continuous_logNormG.pow D').inv₀ fun g =>
      (pow_pos (zero_lt_one.trans_le (d.one_le_logNormG g)) D').ne')
  have hm : ((d.baseToM (d.base.diag a) : ↥d.flagLeviZ.M) : ↥d.G) = m := d.baseToG_diag a
  obtain ⟨hint, hle₃⟩ := h₃ (d.baseToM (d.base.diag a))
  have hδ := d.modularCharacter_flagLeviZ_baseToG (d.base.diag a)
  -- Step 4: the chain of estimates
  have hU : ∫ u : ↥d.flagLeviZ.U, F' (m * u) ∂Measure.haar ≤
      C₃ * (C₄ * C₂) * (IW₀.xiHC (d.base.diag a) * (d.logNormG m ^ D)⁻¹) := by
    have h5 : ∫ u : ↥d.flagLeviZ.U, F' (m * u) ∂Measure.haar ≤
        C₃ * IM.xi (d.baseToM (d.base.diag a)) * (d.logNormG m ^ D)⁻¹ := by
      rw [← hm]
      refine le_trans (le_of_eq ?_) hle₃
      refine (one_mul _).symm.trans (congrArg (· * _) ?_)
      exact (((congrArg (fun x : NNReal => Real.sqrt x) hδ).trans (by simp))).symm
    have h6 : IM.xi (d.baseToM (d.base.diag a)) ≤ C₄ * (C₂ * IW₀.xiHC (d.base.diag a)) :=
      (h₄ _).trans (mul_le_mul_of_nonneg_left (h₂ _).2 hC₄.le)
    refine h5.trans ?_
    calc _ ≤ C₃ * (C₄ * (C₂ * IW₀.xiHC (d.base.diag a))) * (d.logNormG m ^ D)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hC₃.le) (hσ m D)
      _ = _ := by ring
  have hUint : Integrable (fun u : ↥d.flagLeviZ.U => F' (m * u)) Measure.haar := by
    rw [← hm]; exact hint
  calc ∫⁻ n : ↥d.N, ENNReal.ofReal
        (IW.xiHC (m * d.inr n) * (d.logNormG (m * d.inr n) ^ D')⁻¹) ∂Measure.haar
      ≤ ∫⁻ n : ↥d.N, ENNReal.ofReal C₁ * ENNReal.ofReal (F' (m * d.equivU n))
          ∂Measure.haar := by
        refine lintegral_mono fun n => ?_
        rw [← ENNReal.ofReal_mul hC₁.le]
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (h₁ _).2 (hσ _ D')).trans
          (le_of_eq (mul_assoc _ _ _)))
    _ = ENNReal.ofReal C₁ * (κ * ENNReal.ofReal
          (∫ u : ↥d.flagLeviZ.U, F' (m * u) ∂Measure.haar)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        have hmeas : Measurable fun u : ↥d.flagLeviZ.U => ENNReal.ofReal (F' (m * u)) :=
          (hFc.comp (continuous_const.mul continuous_subtypeVal)).measurable.ennreal_ofReal
        rw [ofReal_integral_eq_lintegral_ofReal hUint (.of_forall fun _ => hF0 _)]
        refine Eq.trans ?_ (lintegral_smul_measure κ _)
        rw [← hκ', lintegral_map hmeas (show Measurable d.equivU from
          d.equivU.continuous.measurable)]
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal κ * ENNReal.ofReal
          (C₃ * (C₄ * C₂) * (IW₀.xiHC (d.base.diag a) * (d.logNormG m ^ D)⁻¹))) := by
        rw [ENNReal.ofReal_coe_nnreal]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hκ.le, ← ENNReal.ofReal_mul hC₁.le]
        congr 1; ring

private theorem inv_pow_le_of_le_mul {x y C : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ C * x)
    (D : ℕ) : (x ^ D)⁻¹ ≤ C ^ D * (y ^ D)⁻¹ := by
  rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity)
    (div_pos (pow_pos (pos_of_mul_pos_left (hy.trans_le h) hx.le) D) (by positivity)), inv_div,
    div_le_iff₀ (pow_pos (pos_of_mul_pos_left (hy.trans_le h) hx.le) D), mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ hy.le h D

/-- `σ_{G₀} ≤ C σ_G` on `GSpin(W)`. -/
theorem exists_logNormG_base_diag_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : GSpin d.QW,
      d.base.logNormG (d.base.diag a) ≤ C * d.logNormG (d.diag a) := by
  obtain ⟨C, hC, h⟩ := exists_logNorm_le_of_affine (F := F)
    ((LinearMap.inl F (CliffordAlgebra d.QW) (CliffordAlgebra d.base.QV) +
      LinearMap.inr F (CliffordAlgebra d.QW) (CliffordAlgebra d.base.QV) ∘ₗ
        (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.base.QW d.base.QZ)).toLinearMap) ∘ₗ
      LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) (0 : d.base.ambient)
  have key : ∀ a : GSpin d.QW, (((d.base.diag a : ↥d.base.G) : d.base.ambientˣ) : d.base.ambient) =
      ((LinearMap.inl F (CliffordAlgebra d.QW) (CliffordAlgebra d.base.QV) +
        LinearMap.inr F (CliffordAlgebra d.QW) (CliffordAlgebra d.base.QV) ∘ₗ
          (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.base.QW d.base.QZ)).toLinearMap) ∘ₗ
        LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
          (((d.diag a : ↥d.G) : d.ambientˣ) : d.ambient) + 0 := fun a =>
    Prod.ext ((add_zero _).trans (add_zero _)).symm ((add_zero _).trans (zero_add _)).symm
  refine ⟨C, hC, fun a => h _ _ _ _ (key a) ?_⟩
  rw [← map_inv, ← map_inv]
  exact key a⁻¹

/-- **Thesis Lemma 8.2.1(ii)** (adapted from BP Lemma 6.5.1(ii)):
there is `d₀ > 0` with `∫_{H(F)/A_{G,H}(F)} Ξ^G(h) σ(h)^{-d₀} dh < ∞`.

Non-archimedean proof; the statement has the same form over `ℝ` and `ℂ`. -/
theorem lemma_6_5_1_ii (IW : d.IwasawaDatum) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ Integrable (fun q : d.HmodAGH =>
      IW.xiHC (Quotient.out q : ↥d.H) * d.logNormMod (Quotient.out q : ↥d.H) ^ (-d₀))
      Measure.haar := by
  -- the datum `G₀ ⊇ H₀` of `(W, V₀)`, and the exponents
  obtain ⟨Fl, hFl⟩ := IsotropicFlag.exists_isFull d.base.QV
  obtain ⟨IW₀, -, -⟩ := exists_iwasawaDatum_of_isFull (d := d.base) IW.fullW hFl
  obtain ⟨D, hD⟩ := d.base.exists_lintegral_xiHC_pair_one_lt_top IW₀
  obtain ⟨C₃, ε, hC₃, hε, h₃⟩ := exists_xiHC_diag_le_sq (d := d.base) rfl IW₀
  obtain ⟨C₄, hC₄, h₄⟩ := d.exists_logNormG_base_diag_le
  obtain ⟨D', C, hC, h⟩ := d.exists_lintegral_N_xiHC_le IW IW₀ D
  have hC₄' : 0 < C₄ := zero_lt_one.trans_le hC₄
  -- `Ξ^{G₀}(a) σ_G(a)^{-D} ≤ C₃ C₄^D Ξ^{G₀}(a_W, 1)² σ_{G₀}(a)^{-D}`
  have hpt : ∀ a : GSpin d.QW,
      C * (IW₀.xiHC (d.base.diag a) * (d.logNormG (d.diag a) ^ D)⁻¹) ≤
        C * C₃ * C₄ ^ D * (IW₀.xiHC (d.base.pair (a, 1)) ^ 2 *
          (d.base.logNormG (d.base.diag a) ^ D)⁻¹) := fun a => by
    have hσ := zero_lt_one.trans_le (d.one_le_logNormG (d.diag a))
    have hσ₀ := zero_lt_one.trans_le (d.base.one_le_logNormG (d.base.diag a))
    have h5 : IW₀.xiHC (d.base.diag a) ≤ C₃ * IW₀.xiHC (d.base.pair (a, 1)) ^ 2 :=
      (h₃ a).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg hε.le (d.base.isLogNorm_logNormMod.nonneg _)))))
    have h6 : (d.logNormG (d.diag a) ^ D)⁻¹ ≤
        C₄ ^ D * (d.base.logNormG (d.base.diag a) ^ D)⁻¹ := by
      exact inv_pow_le_of_le_mul hσ hσ₀ (h₄ a) D
    calc _ ≤ C * ((C₃ * IW₀.xiHC (d.base.pair (a, 1)) ^ 2) *
          (C₄ ^ D * (d.base.logNormG (d.base.diag a) ^ D)⁻¹)) := by gcongr
      _ = _ := by ring
  -- integrability on `H`
  have hcont : Continuous fun h : ↥d.H => IW.xiHC h :=
    IW.toIwasawaDecomp.continuous_xi.comp continuous_subtypeVal
  have hcσ : Continuous fun h : ↥d.H => (d.logNormG h ^ D')⁻¹ :=
    ((d.continuous_logNormG.comp continuous_subtypeVal).pow D').inv₀ fun h =>
      (pow_pos (zero_lt_one.trans_le (d.one_le_logNormG h)) D').ne'
  have hint : Integrable (fun h : ↥d.H => IW.xiHC h * (d.logNormG h ^ D')⁻¹) Measure.haar := by
    refine ⟨(hcont.mul hcσ).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun h =>
      mul_nonneg (d.xiHC_nonneg IW _)
        (inv_nonneg.2 (pow_nonneg (d.isLogNorm_logNormG.nonneg _) D')))]
    obtain ⟨c, -, hc, hH⟩ := d.exists_lintegral_H
    refine (hH _ (hcont.mul hcσ).measurable.ennreal_ofReal).trans_lt
      (ENNReal.mul_lt_top hc.lt_top ?_)
    refine lt_of_le_of_lt (lintegral_mono fun a => (h a).trans
      ((ENNReal.ofReal_le_ofReal (hpt a)).trans_eq (ENNReal.ofReal_mul (by positivity)))) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD
  -- passage to `H/A_{G,H}`
  have hq := d.integrable_HmodAGH_of_integrable_H hcont
    (fun h => IW.toIwasawaDecomp.xi_nonneg _) (fun s hs h => d.xiHC_AGHinH_mul IW hs h) D' hint
  refine ⟨D' + 1, by positivity, hq.mono' ((d.measurable_xiHC_out IW).mul
    (d.measurable_logNormMod_out.pow_const _)).aestronglyMeasurable (.of_forall fun q => ?_)⟩
  set h : ↥d.H := Quotient.out q
  have hx := d.isLogNorm_logNormMod.one_le (h : ↥d.G)
  have hxi : 0 ≤ IW.xiHC (h : ↥d.G) := IW.toIwasawaDecomp.xi_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg hxi (Real.rpow_nonneg (zero_le_one.trans hx) _))]
  refine mul_le_mul_of_nonneg_left ?_ hxi
  rw [← Real.rpow_natCast, ← Real.rpow_neg (zero_le_one.trans hx)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

end GGPData

end GSpinGGP
