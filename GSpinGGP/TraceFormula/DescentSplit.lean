/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.FixCentralizerProduct
import GSpinGGP.TraceFormula.JHatSelfDual
import GSpinGGP.TraceFormula.ZeroOrbitAux
import GSpinGGP.TraceFormula.DescentClassMatch
import GSpinGGP.TraceFormula.MGeomDescent
import GSpinGGP.TraceFormula.GermBoundTorus

/-!
# Quasi-characters on the regular set

* `isRegularSS_lieCentralizer_of_mem_regularSet`: at a regular semisimple `g ∈ G(F)`, every
  element of `𝔤_g` is regular semisimple in `𝔤_g` (`𝔤_g` is abelian and the trace form is
  nondegenerate on it, so it has no nonzero nilpotent element).
* `continuousOn_regularSet_of_isQuasiCharacter`: a quasi-character is locally constant, hence
  continuous, on `G_reg(F)`. At regular `g` the only nilpotent orbit of `𝔤_g` is `0` and
  `ĵ(0, ·) = 1`, so the local expansion makes `θ` constant on `g e^{ω ∩ 𝔤_g}`; the conjugates of
  this set fill a neighbourhood of `g` (`exists_isOpen_forall_eq_conj_mul_expA`), and `θ` is
  invariant on `G_reg(F)` (Beuzart-Plessis, Astérisque 418, §4.1; Thesis §4.1.1).
* `integrable_weight_mul_descended_eval`: for `y` regular semisimple in `G'_x(F)`, the
  `Γ`-weighted function `t ↦ D^G(t)^{1/2} θ(ι(y) t)` on a torus `S ≤ T_x` is integrable on the
  compact quotient `S(F)/A(F)`.
-/

open CliffordAlgebra Topology Filter

namespace GSpinGGP

open HypVAux

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- **At a regular semisimple `g`, every element of `𝔤_g` is regular semisimple in `𝔤_g`**: the
nilpotent Jordan part `n` of `X ∈ 𝔤_g` lies in `𝔤_g` (`exists_jordan_lie`), commutes with the
abelian `𝔤_g`, hence is orthogonal to it (`bilin_eq_zero_of_commute_of_isNilpotent`), so `n = 0`
(`restrictForm_lieCentralizer_nondegenerate`). -/
theorem isRegularSS_lieCentralizer_of_mem_regularSet (d : GGPData F) {g : ↥d.G}
    (hg : g ∈ regularSet d.G d.lie) {X : d.ambient}
    (hX : X ∈ lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient)) :
    IsRegularSS (lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient)) X := by
  obtain ⟨hgss, hab⟩ := hg
  have hnd := restrictForm_lieCentralizer_nondegenerate d g hgss
  have hcomm : ∀ a ∈ lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient),
      ∀ c ∈ lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient), Commute a c := by
    intro a ha c hc
    have h0 := congrArg Subtype.val (hab.trivial
      (⟨a, ha⟩ : ↥(lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient))) ⟨c, hc⟩)
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero] at h0
    exact sub_eq_zero.mp h0
  obtain ⟨hXl, hXg⟩ := mem_lieCentralizer.mp hX
  obtain ⟨s, -, n, hn, hss, hnil, rfl, hsn⟩ := d.exists_jordan_lie hXl
  have hng : n ∈ lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) :=
    mem_lieCentralizer.mpr ⟨hn, ((hsn _ (show Commute (s + n) _ from hXg.symm)).2).eq.symm⟩
  have hn0 : n = 0 := by
    have := hnd.2 ⟨n, hng⟩ fun Z => bilin_eq_zero_of_commute_of_isNilpotent d
      (hcomm _ Z.property _ hng) hnil
    exact congrArg Subtype.val this
  subst hn0
  rw [add_zero] at hX ⊢
  refine ⟨hss, ⟨fun a b => Subtype.ext ?_⟩⟩
  have ha := (mem_lieCentralizer.mp a.property).1
  have hb := (mem_lieCentralizer.mp b.property).1
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, (hcomm _ ha _ hb).eq, sub_self,
    ZeroMemClass.coe_zero]

/-- **A quasi-character is continuous on `G_reg(F)`** (it is locally constant there; Thesis
§4.1.1, Beuzart-Plessis §4.1). -/
theorem continuousOn_regularSet_of_isQuasiCharacter (d : GGPData F) (ψ : NontrivialAddChar F)
    {θ : ↥d.G → ℂ} (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ) :
    ContinuousOn θ (regularSet d.G d.lie) := by
  intro g hg
  have hgss : IsSS F ((g : d.ambientˣ) : d.ambient) := hg.1
  obtain ⟨c, -, ω, hω, hexp⟩ := hθ.2 g hgss
  have hnd := restrictForm_lieCentralizer_nondegenerate d g hgss
  have hreg : ∀ X : ↥(lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient)),
      IsRegularSS (lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient)) (X : d.ambient) :=
    fun X => isRegularSS_lieCentralizer_of_mem_regularSet d hg X.property
  have hsub : ∀ O : NilOrbit (grpCentralizer d.G (g : d.ambientˣ))
      (lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient)), O = zeroOrbit _ _ := by
    intro O
    induction O using Quotient.inductionOn with
    | h X =>
      obtain ⟨X, hX, hn⟩ := X
      obtain rfl : X = 0 := eq_zero_of_isSS_of_isNilpotent (hreg ⟨X, hX⟩).1 hn
      rfl
  have hsd : ∃ μ, IsSelfDual μ
      (restrictForm (lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient)) d.bilin) ψ :=
    ⟨_, isSelfDual_selfDualHaar_of_nondegenerate _ hnd ψ⟩
  have hval : ∀ X ∈ ω, X ∈ lieCentralizer d.lie ((g : d.ambientˣ) : d.ambient) →
      ∀ y : ↥d.G, ((y : d.ambientˣ) : d.ambient) = ((g : d.ambientˣ) : d.ambient) * expA F X →
        θ y = c (zeroOrbit _ _) := by
    intro X hXω hX y hy
    rw [hexp X hXω hX (hreg ⟨X, hX⟩) y hy,
      finsum_eq_single _ (zeroOrbit _ _) (fun O hO => (hO (hsub O)).elim),
      jHat_zeroOrbit_eq_one _ _ _ ψ hsd hreg hX, mul_one]
  have hθg : θ g = c (zeroOrbit _ _) :=
    hval 0 (mem_of_mem_nhds hω) (zero_mem _) g (by rw [expA_zero_eq_one, mul_one])
  obtain ⟨Ω, hΩo, hgΩ, hΩ⟩ := d.exists_isOpen_forall_eq_conj_mul_expA g hgss hω
  refine (continuousWithinAt_const (b := θ g)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [inter_mem_nhdsWithin _ (hΩo.mem_nhds hgΩ)] with r ⟨hrreg, hrΩ⟩
  obtain ⟨k, z, -, rfl, Y, hYω, hYl, hzY⟩ := hΩ r hrΩ
  have hgz : g * z ∈ regularSet d.G d.lie := by
    have := conj_mem_regularSet d k⁻¹ _ hrreg
    rwa [show k⁻¹ * (k * (g * z) * k⁻¹) * k⁻¹⁻¹ = g * z by group] at this
  have hv : (((g * z : ↥d.G) : d.ambientˣ) : d.ambient) =
      ((g : d.ambientˣ) : d.ambient) * expA F Y := by
    rw [← hzY]; rfl
  rw [hθ.1 k (g * z) hgz, hval Y hYω hYl (g * z) hv, hθg]

section Integrable

open MeasureTheory

variable (d : GGPData F) {x : ↥(GSpin d.QW)} (hx : IsNondeg (d.QW.comp (fixedSub x).subtype))

local notation "d'" => d.restrictFix x hx

open Classical in
/-- **The `Γ`-weighted descended function is integrable on `S(F)/A(F)`** (Thesis §6.5, the
integrals over `T(F)/A_{G,H}(F)` in the descent of `m_{geom}`). For `S` a torus `T_u` (`u ∈ U`)
inside `T_x` and `y` regular semisimple in `G'_x(F)`, the function
`q ↦ 1_{U ∩ S_♮}(t) D^G(t)^{1/2} 1_W(q) θ(ι(y) t)` (`t` the representative of `q`) is integrable
for the probability Haar measure. On `D = U ∩ S_♮` (open: `hUoT`, `isOpen_torusNat`) the point
`ι(y) t` is regular (`isRegularSS_fixEmbed_mul`), so the function is continuous there
(`continuousOn_regularSet_of_isQuasiCharacter`, `continuousOn_weylDisc_torusNat`) and invariant
under the scalars (`descended_mul_scalar`, `weylDisc_diag_scalar_mul`), hence measurable
(`aestronglyMeasurable_comp_out`). It is bounded: `D^G(ι(y) t) = D^{G'}(y) D^G(t)` (`hdom`) with
`D^{G'}(y) > 0`, `(D^G)^{1/2} θ` is locally bounded (Beuzart-Plessis, Astérisque 418,
Prop. 4.1.1(ii)), and `S(F)/A(F)` is compact (`compactSpace_txGammaTorus`,
`exists_bound_of_locallyBounded`). -/
theorem integrable_weight_mul_descended_eval (ψ : NontrivialAddChar F)
    {χ : CentralCharOn d} {θ : ↥d.G → ℂ} (hθ : θ ∈ QC d χ)
    {U : Set ↥(GSpin d.QW)}
    (hUoT : IsOpen (Subtype.val ⁻¹' U : Set ↥(d.torusOf x)))
    (hUsc : ∀ u ∈ U, ∀ c : Fˣ, u * scalarGSpin d.QW c ∈ U)
    (hUfix : ∀ u ∈ U, u ∈ d.torusOf x → fixedSub u = fixedSub x)
    (S : d.TxGammaTorus x U)
    {y : ↥(d').G} (hyreg : y ∈ regularSet (d').G (d').lie)
    (hdom : ∀ u ∈ U, u ∈ d.torusOf x →
      (∀ g : ↥d.G, g * (d.fixEmbed hx y * d.diag u) = (d.fixEmbed hx y * d.diag u) * g →
        g * d.diag x = d.diag x * g) ∧
      weylDisc d.lie ((d.fixEmbed hx y * d.diag u : ↥d.G) : d.ambientˣ) =
        weylDisc (d').lie ((y : ↥(d').G) : (d').ambientˣ) *
          weylDisc d.lie ((d.diag u : ↥d.G) : d.ambientˣ))
    (W : Set (d.TorusQuot S.val)) :
    letI : MeasurableSpace (d.TorusQuot S.val) := borel _
    haveI : BorelSpace (d.TorusQuot S.val) := ⟨rfl⟩
    MeasurableSet W →
    Integrable (fun q : d.TorusQuot S.val =>
      (if ((Quotient.out q : ↥S.val) : ↥(GSpin d.QW)) ∈ U ∧
          d.IsGammaElt (Quotient.out q : ↥S.val) ∧
          d.torusOf (Quotient.out q : ↥S.val) = S.val then
        (Real.sqrt (weylDisc d.lie ((d.diag (Quotient.out q : ↥S.val) : ↥d.G) : d.ambientˣ)) : ℂ)
      else 0) *
        W.indicator (fun q' => θ (d.fixEmbed hx y * d.diag (Quotient.out q' : ↥S.val))) q)
      (probHaar (d.TorusQuot S.val)) := by
  intro hW
  let _ : MeasurableSpace (d.TorusQuot S.val) := borel _
  have _ : BorelSpace (d.TorusQuot S.val) := ⟨rfl⟩
  have hcpt : CompactSpace (↥S.val ⧸ d.scalarsIn S.val) := d.compactSpace_txGammaTorus S
  have hTx : ∀ b : ↥S.val, (b : ↥(GSpin d.QW)) ∈ d.torusOf x := fun b => S.property.1 b.property
  let D : Set ↥S.val := {b | (b : ↥(GSpin d.QW)) ∈ U ∧ d.IsGammaElt (b : ↥(GSpin d.QW)) ∧
    d.torusOf (b : ↥(GSpin d.QW)) = S.val}
  let g : ↥S.val → ℂ := fun b =>
    (Real.sqrt (weylDisc d.lie ((d.diag (b : ↥(GSpin d.QW)) : ↥d.G) : d.ambientˣ)) : ℂ) *
      θ (d.fixEmbed hx y * d.diag (b : ↥(GSpin d.QW)))
  let f : ↥S.val → ℂ := D.indicator g
  have hreg : ∀ b ∈ D, d.fixEmbed hx y * d.diag (b : ↥(GSpin d.QW)) ∈ regularSet d.G d.lie :=
    fun b hb => d.isRegularSS_fixEmbed_mul hx y (hTx b) (hUfix _ hb.1 (hTx b)) hb.2.1
      (hdom _ hb.1 (hTx b)).1 hyreg
  have hDo : IsOpen D :=
    (hUoT.preimage (continuous_subtypeVal.subtype_mk fun b => hTx b)).inter
      (isOpen_torusNat d S.val)
  -- right multiplication by `A(F) ∩ S(F)` is multiplication by a scalar
  have hscal : ∀ (b : ↥S.val), ∀ n ∈ d.scalarsIn S.val, ∃ c : Fˣ,
      ((b * n : ↥S.val) : ↥(GSpin d.QW)) = (b : ↥(GSpin d.QW)) * scalarGSpin d.QW c := by
    intro b n hn
    obtain ⟨c, hc⟩ := Subgroup.mem_subgroupOf.mp hn
    exact ⟨c, by rw [Subgroup.coe_mul, ← hc]⟩
  have hDinv : ∀ (b : ↥S.val) (c : Fˣ),
      ((b : ↥(GSpin d.QW)) * scalarGSpin d.QW c ∈ U ∧
        d.IsGammaElt ((b : ↥(GSpin d.QW)) * scalarGSpin d.QW c) ∧
        d.torusOf ((b : ↥(GSpin d.QW)) * scalarGSpin d.QW c) = S.val) ↔ b ∈ D := by
    intro b c
    have hUiff : (b : ↥(GSpin d.QW)) * scalarGSpin d.QW c ∈ U ↔ (b : ↥(GSpin d.QW)) ∈ U := by
      refine ⟨fun h => ?_, fun h => hUsc _ h c⟩
      have h' := hUsc _ h c⁻¹
      rwa [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at h'
    rw [hUiff, ← (scalarGSpin_commute d.QW c b).eq, isGammaElt_scalar_mul_iff, torusOf_scalar_mul]
    exact Iff.rfl
  have hinv : ∀ (b : ↥S.val), ∀ n ∈ d.scalarsIn S.val, f (b * n) = f b := by
    intro b n hn
    obtain ⟨c, hc⟩ := hscal b n hn
    change D.indicator g (b * n) = D.indicator g b
    by_cases hb : b ∈ D
    · have hbn : b * n ∈ D := by
        change (_ ∧ _ ∧ _)
        rw [hc]
        exact (hDinv b c).mpr hb
      rw [Set.indicator_of_mem hbn, Set.indicator_of_mem hb]
      simp only [g]
      rw [hc, ← (scalarGSpin_commute d.QW c b).eq, weylDisc_diag_scalar_mul,
        (scalarGSpin_commute d.QW c b).eq, d.descended_mul_scalar hx hθ _ c y (hreg b hb)]
    · have hbn : b * n ∉ D := by
        change ¬ (_ ∧ _ ∧ _)
        rw [hc]
        exact mt (hDinv b c).mp hb
      rw [Set.indicator_of_notMem hbn, Set.indicator_of_notMem hb]
  have hφ : Continuous fun b : ↥S.val => d.fixEmbed hx y * d.diag (b : ↥(GSpin d.QW)) :=
    continuous_const.mul ((continuous_diag d).comp continuous_subtypeVal)
  have hfc : ContinuousOn f D := by
    have hg : ContinuousOn g D := by
      refine (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_weylDisc_torusNat d S.val).mono fun b (hb : b ∈ D) => hb.2))).mul ?_
      exact (continuousOn_regularSet_of_isQuasiCharacter d ψ (hθ.1 ψ)).comp hφ.continuousOn hreg
    exact hg.congr fun b hb => Set.indicator_of_mem hb g
  have hf0 : ∀ b ∉ D, f b = 0 := fun b hb => Set.indicator_of_notMem hb g
  have hmeas := aestronglyMeasurable_comp_out (d.scalarsIn S.val) (probHaar (d.TorusQuot S.val))
    hinv hDo hf0 hfc
  -- a uniform bound, from local boundedness (BP Prop 4.1.1(ii)) and compactness of `S(F)/A(F)`
  have hy0 : 0 < Real.sqrt (weylDisc (d').lie ((y : ↥(d').G) : (d').ambientˣ)) :=
    Real.sqrt_pos.mpr (weylDisc_pos (d') y)
  obtain ⟨C, hC⟩ := exists_bound_of_locallyBounded (d.scalarsIn S.val) (fun b => ‖f b‖)
    (fun b n hn => by simp only [hinv b n hn]) (fun b => by
      obtain ⟨V, hV, C, hC⟩ := bp_sqrt_weylDisc_mul_locallyBounded d ψ (hθ.1 ψ)
        (d.fixEmbed hx y * d.diag (b : ↥(GSpin d.QW)))
      refine ⟨_, hφ.continuousAt.preimage_mem_nhds hV, max C 0 /
        Real.sqrt (weylDisc (d').lie ((y : ↥(d').G) : (d').ambientˣ)), fun b' hb' => ?_⟩
      by_cases hD : b' ∈ D
      · have h1 := hC _ hb' (hreg b' hD)
        rw [(hdom _ hD.1 (hTx b')).2, Real.sqrt_mul (weylDisc_pos (d') y).le] at h1
        simp only [f, Set.indicator_of_mem hD, g, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        rw [le_div_iff₀ hy0]
        nlinarith [le_max_left C 0]
      · simp only [hf0 b' hD, norm_zero]
        exact div_nonneg (le_max_right _ _) hy0.le)
  have hint : Integrable (fun q : d.TorusQuot S.val => f (Quotient.out q))
      (probHaar (d.TorusQuot S.val)) :=
    Integrable.of_bound hmeas C (Eventually.of_forall fun q => hC _)
  refine (hint.indicator hW).congr (Eventually.of_forall fun q => ?_)
  beta_reduce
  by_cases hq : q ∈ W
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq]
    split_ifs with h
    · exact Set.indicator_of_mem (s := D) h g
    · rw [zero_mul]
      exact Set.indicator_of_notMem (s := D) h g
  · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, mul_zero]

end Integrable

end GGPData

end GSpinGGP
