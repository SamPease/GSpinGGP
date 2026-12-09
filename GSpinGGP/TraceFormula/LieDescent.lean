/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieScuspIntegral
import GSpinGGP.TraceFormula.MeasH0Conj
import GSpinGGP.TraceFormula.LogAG
import GSpinGGP.Foundations.IntegralImage
import GSpinGGP.TraceFormula.TorusSliceAssembly

/-!
# Descent from `G` to `𝔤⁰` near `1`: the slices of Thesis Prop 12.4.1(i) and Prop 12.1.1(iv)

`exists_lie_descent` (`TraceFormula/Lie.lean`) says: for triples without a hyperbolic-plane factor
there is an open, closed, invariant, `A_G(F)`-stable `Ω ∋ 1` such that every `f ∈ 𝒞_scusp`
supported in `Ω` has a strongly cuspidal `F` on `𝔤⁰(F)` with `J(f) = J^Lie(F)` and
`m_geom(θ_f) = m^Lie_geom(θ_F)`.  This file fixes the construction of the thesis
(Thesis §12.4, BP §3.3, §11.7): `Ω = A_G(F)·exp(ω)` for a `G(F)`-excellent neighbourhood `ω` of `0`
in `𝔤⁰(F)`, and `F = f_ω`, `f_ω(X) = f(e^X)` on `ω` and `0` off `ω` (`liftLie`, in
`TraceFormula/LiftLie.lean`).  (In the `p`-adic
case `j_G^H = 1` on a small enough `ω`, so `(j_G^H)^{1/2} f_ω = f_ω`.)  It then proves
`exists_lie_descent` (as `exists_lie_descent_of_slices`) from four separate statements:

* `exists_isLieDescentNbhd` (proved, `TraceFormula/DescentNbhd.lean`, where `IsLieDescentNbhd` and
  `IsConjSmall` are defined): such neighbourhoods exist inside every `ω₀^{G(F)}` (Waldspurger 2010 §3.1 for `𝔤 = 𝔷 ⊕ 𝔤⁰`, BP §3.3);
* `kernelK_eq_kernelLie_liftLie` (proved): the kernels agree, `K(f, x) = K^Lie(f_ω, x)` for every
  `x ∈ G(F)` (BP (3.3.2) on `H`, Thesis Prop 12.4.1(i)); hence `J(f) = J^Lie(f_ω)`
  (`distribJ_eq_distribJLie_liftLie`, proved);
* `isLieScusp_liftLie` (proved): `f_ω ∈ S_scusp(𝔤⁰(F))` (Thesis §12.4; Waldspurger 2010 §8.2:
  `TraceFormula/LiftLie.lean` and `TraceFormula/LieScuspIntegral.lean`);
* `torusIntegral_eq_torusIntegralLie_liftLie` (proved): torus by torus, for every `s > 0`,
  `∫_{T(F)/A_{G,H}(F)} D^G(t)^{1/2} c_{θ_f,O_t}(t) Δ(t)^{s−1/2} dt =
  ∫_{𝔱⁰(F)} D^G(X)^{1/2} c_{θ_F,O_X}(X) Δ(X)^{s−1/2} dX` (Thesis (12.1.10), torus by torus,
  with `j_G^H = 1`); hence `m_{geom,s}(θ_f) = m^Lie_{geom,s}(θ_F)` for every `s > 0` and
  `m_geom(θ_f) = m^Lie_geom(θ_F)` (`mGeom_eq_mGeomLie_of_torusIntegral`, proved: no convergence is needed,
  the two functions of `s` agree on `s > 0`).

The torus slice is proved in the generality of Thesis (12.1.13): for any `θ ∈ QC(G(F), χ)`
vanishing on the regular set off `A_G(F)·Ω₀` and any `θ'` on `𝔤⁰(F)` with `θ' = θ ∘ exp` on the
regular points of `ω`, `θ' = 0` on those off `ω`, and local expansions on `ω`
(`exists_nhds_torusIntegral_eq_torusIntegralLie_of_eqOn`, `exists_nhds_mGeomS_eq_mGeomLieS_of_eqOn`,
`exists_nhds_mGeomS_eq_mGeomLieS_liftLie`).

Each of the four is stated in the form "there is a neighbourhood `ω₀` of `0` such that the claim
holds for every descent neighbourhood `ω ⊆ ω₀^{G(F)}`", so that the smallness conditions of the
slices can be intersected.

For the last slice, `θ_F = θ_f ∘ exp` on the regular points of `ω` is `thetaFLie_liftLie_eq`
(`TraceFormula/ThetaExp.lean`), and the local expansions of `θ_F` are
`exists_hasGermExpansionLie_thetaFLie` (`TraceFormula/TorusSliceGerm.lean`, from Luo Thm 7.3.3).
-/

noncomputable section

open MeasureTheory Topology Filter

open scoped Pointwise

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-! ## 2. The slices (Thesis Prop 12.4.1(i), Prop 12.1.1(iv)) -/

/-- **The kernels agree near `1`**, uniformly in `ψ` (Thesis Prop 12.4.1(i), BP (3.3.2) on `H`):
the smallness neighbourhood `ω₀` does not depend on the additive character `ψ`.

Proof: `x⁻¹hx ∈ Ω` iff `h ∈ Ω`, and `H(F) ∩ A_G(F)·exp(ω) = A_{G,H}(F)·exp(ω ∩ 𝔥⁰(F))`
(`exists_nhds_mem_H_of_mul_AG_of_conj`: if `h = a e^X ∈ H(F)` with `a ∈ A_G(F)`, then
`e^{m^k X} ∈ A_G(F) H(F)` with `m^k X → 0`, so `m^k X ∈ 𝔥⁰ + 𝔷` by the logarithm near `1`,
`eventually_exists_sub_mem_lieH0_of_mul_AG`, and `X ∈ 𝔥⁰` as `X ∈ 𝔤⁰`; `A_G ∩ H = A_{G,H}`);
`f(x⁻¹ a e^X x) = f_ω(x⁻¹Xx)` for `a ∈ A_{G,H}(F)` (`χ` is trivial there); `ξ(e^X) = ψ(λ(X))`
(`xi_eq_xiLie_of_expA`); and `X ↦ e^X A_{G,H}(F)` is a measurable embedding of `ω ∩ 𝔥⁰(F)` into
`H(F)/A_{G,H}(F)` carrying `dX` to `dh` (`exists_nhds_eq_of_expA_eq_mul_AGH`,
`measurableSet_image_and_measH0_eq_haar_image_of_conj_small`), so the two integrals agree
(`integral_eq_integral_of_measure_image_eq`). -/
theorem kernelK_eq_kernelLie_liftLie_forall (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ (ψ : NontrivialAddChar F),
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ (d.AG : Set ↥d.G) * Ω₀ →
        ∀ x : ↥d.G, kernelK d ψ f x = d.kernelLie ψ (d.liftLie ω f) x := by
  classical
  obtain ⟨ω₁, hω₁, hmeas⟩ := d.measurableSet_image_and_measH0_eq_haar_image_of_conj_small
  obtain ⟨ω₂, hω₂, hinj⟩ := d.exists_nhds_eq_of_expA_eq_mul_AGH
  obtain ⟨ω₃, hω₃, hAG⟩ := d.exists_nhds_mem_H_of_mul_AG_of_conj hW hV
  refine ⟨ω₁ ∩ ω₂ ∩ ω₃, inter_mem (inter_mem hω₁ hω₂) hω₃,
    fun ω Ω₀ hω hsmall ψ f hf hsupp x => ?_⟩
  obtain ⟨eh, heh⟩ := hω.exp_homeo
  -- `S = ω ∩ 𝔥⁰(F)`
  set S : Set ↥d.lieH0 := {X | d.lieH0Incl X ∈ ω} with hSdef
  have hinclc : Continuous d.lieH0Incl :=
    continuous_subtypeVal.subtype_mk _
  have hSo : IsOpen S := hω.isOpen.preimage hinclc
  have hSm : MeasurableSet S := hSo.measurableSet
  have hsm : ∀ X ∈ S, ∃ g : ↥d.G, ∃ Y ∈ ω₁ ∩ ω₂ ∩ ω₃,
      (X : d.ambient) = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) :=
    fun X hX => hsmall _ hX
  -- `X ↦ e^X ∈ H(F)` on `S`
  let gS : ↥S → ↥d.G := fun X => ((eh ⟨d.lieH0Incl X.val, X.property⟩ : ↥Ω₀) : ↥d.G)
  have hgS : ∀ X : ↥S, ((gS X : d.ambientˣ) : d.ambient) = expA F ((X.val : ↥d.lieH0) : d.ambient) :=
    fun X => heh _
  have hgSH : ∀ X : ↥S, gS X ∈ d.H := fun X => d.mem_H_of_expA X.val.property (hgS X)
  let e : ↥S → d.HmodAGH := fun X => ((⟨gS X, hgSH X⟩ : ↥d.H) : d.HmodAGH)
  have hec : Continuous e := by
    refine QuotientGroup.continuous_mk.comp (Continuous.subtype_mk ?_ _)
    exact continuous_subtypeVal.comp (eh.continuous.comp
      ((hinclc.comp (continuous_subtypeVal)).subtype_mk _))
  -- `e(T)` is the image of `T` in the measure identity
  have himg : ∀ T : Set ↥S, e '' T = {q : d.HmodAGH | ∃ X ∈ Subtype.val '' T, ∃ h : ↥d.H,
      (((h : ↥d.G) : d.ambientˣ) : d.ambient) = expA F ((X : d.ambient)) ∧
      q = (h : d.HmodAGH)} := by
    intro T
    ext q
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X.val, ⟨X, hX, rfl⟩, ⟨gS X, hgSH X⟩, hgS X, rfl⟩
    · rintro ⟨_, ⟨X, hX, rfl⟩, h, hh, rfl⟩
      refine ⟨X, hX, ?_⟩
      have : (⟨gS X, hgSH X⟩ : ↥d.H) = h :=
        Subtype.ext (Subtype.ext (Units.ext ((hgS X).trans hh.symm)))
      simp only [e, this]
  have hsmT : ∀ T : Set ↥S, ∀ X ∈ Subtype.val '' T, ∃ g : ↥d.G, ∃ Y ∈ ω₁,
      (X : d.ambient) = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) := by
    rintro T _ ⟨X, -, rfl⟩
    obtain ⟨g, Y, hY, hXY⟩ := hsm X.val X.property
    exact ⟨g, Y, hY.1.1, hXY⟩
  have heinj : Function.Injective e := by
    intro X X' hXX
    have hsm2 : ∀ Z : ↥S, ∃ g : ↥d.G, ∃ Y ∈ ω₂,
        ((Z.val : ↥d.lieH0) : d.ambient) =
          ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) := fun Z => by
      obtain ⟨g, Y, hY, hXY⟩ := hsm Z.val Z.property
      exact ⟨g, Y, hY.1.2, hXY⟩
    exact Subtype.ext (Subtype.ext (hinj _ _ (d.lieH0_le_lie0 X.val.property) (d.lieH0_le_lie0 X'.val.property)
      (hsm2 X) (hsm2 X') ⟨gS X, hgSH X⟩ ⟨gS X', hgSH X'⟩ (hgS X) (hgS X') hXX))
  have he : MeasurableEmbedding e :=
    { injective := heinj
      measurable := hec.measurable
      measurableSet_image' := fun T hT => by
        rw [himg]
        exact (hmeas _ (hSm.subtype_image hT) (hsmT T)).1 }
  have hμ : ∀ T : Set ↥S, MeasurableSet T →
      (Measure.haar : Measure d.HmodAGH) (e '' T) = d.measH0 (Subtype.val '' T) := by
    intro T hT
    rw [himg]
    exact (hmeas _ (hSm.subtype_image hT) (hsmT T)).2.symm
  -- `Ad(x⁻¹)` preserves `ω` and its complement
  have hadinv : ∀ Y : ↥d.lieZero, d.adLie0 x⁻¹ Y ∈ ω → Y ∈ ω := by
    intro Y hY
    have := hω.adLie0_mem x _ hY
    have e1 : d.adLie0 x (d.adLie0 x⁻¹ Y) = Y := by
      apply Subtype.ext
      simp only [coe_adLie0]
      simp [mul_assoc]
    rwa [e1] at this
  -- the integrand of `K(f, x)` vanishes off `e(S)`
  have hg : ∀ q ∉ Set.range e, kernelIntegrand d ψ f x (Quotient.out q) = 0 := by
    intro q hq
    by_contra hne
    set h := Quotient.out q with hhdef
    have hfne : f (x⁻¹ * (h : ↥d.G) * x) ≠ 0 := by
      intro h0; apply hne; simp [kernelIntegrand, h0]
    have hmemΩ : x⁻¹ * (h : ↥d.G) * x ∈ (d.AG : Set ↥d.G) * Ω₀ := hsupp hfne
    have hhΩ : (h : ↥d.G) ∈ (d.AG : Set ↥d.G) * Ω₀ := by
      have := hω.isInvariantClopen.2.2.1 x _ hmemΩ
      simpa [mul_assoc] using this
    obtain ⟨a, ha, w, hw, haw⟩ := hhΩ
    replace haw : a * w = (h : ↥d.G) := haw
    obtain ⟨Y, hY⟩ := eh.surjective ⟨w, hw⟩
    have hwY : ((w : d.ambientˣ) : d.ambient) = expA F ((Y : ↥d.lieZero) : d.ambient) := by
      rw [← heh Y, hY]
    obtain ⟨g₀, Y₀, hY₀, hYY₀⟩ := hsmall _ Y.property
    obtain ⟨hYh, hwH, haH⟩ := hAG _ Y.val.property ⟨g₀, Y₀, hY₀.2, hYY₀⟩ a ha w hwY
      (by rw [haw]; exact h.property)
    apply hq
    let X : ↥S := ⟨⟨(Y : d.ambient), hYh⟩, Y.property⟩
    refine ⟨X, ?_⟩
    have hgX : gS X = w := by
      change ((eh ⟨d.lieH0Incl ⟨(Y : d.ambient), hYh⟩, Y.property⟩ : ↥Ω₀) : ↥d.G) = w
      have : (⟨d.lieH0Incl ⟨(Y : d.ambient), hYh⟩, Y.property⟩ : ↥ω) = Y := rfl
      rw [this, hY]
    rw [← Quotient.out_eq q]
    change ((⟨gS X, hgSH X⟩ : ↥d.H) : d.HmodAGH) = ((h : ↥d.H) : d.HmodAGH)
    rw [QuotientGroup.eq]
    have hcent := Subgroup.mem_center_iff.mp (d.AG_le_center ha)
    refine Subgroup.mem_subgroupOf.mpr ?_
    have e2 : (((⟨gS X, hgSH X⟩ : ↥d.H)⁻¹ * h : ↥d.H) : ↥d.G) = a := by
      change (gS X)⁻¹ * (h : ↥d.G) = a
      rw [← haw, hgX, ← hcent w]
      group
    rw [e2]; exact haH
  -- `f_ω(Ad(x⁻¹) X) ξ(X)` vanishes off `S`
  have hφ : ∀ X ∉ S, d.liftLie ω f (d.adLie0 x⁻¹ (d.lieH0Incl X)) *
      d.xiLie ψ (X : d.ambient) = 0 := by
    intro X hX
    rw [d.liftLie_of_notMem f (fun h => hX (hadinv _ h)), zero_mul]
  -- the integrands agree along `e`
  have hgφ : ∀ X : ↥S, kernelIntegrand d ψ f x (Quotient.out (e X)) =
      d.liftLie ω f (d.adLie0 x⁻¹ (d.lieH0Incl X.val)) *
        d.xiLie ψ ((X.val : ↥d.lieH0) : d.ambient) := by
    intro X
    rw [kernelIntegrand_eq_of_mk_eq d χ ψ f hf.2.1 x (Quotient.out_eq (e X))]
    unfold kernelIntegrand
    rw [d.xi_eq_xiLie_of_expA ψ X.val.property (hgS X)]
    congr 1
    refine (d.liftLie_eq f ?_ ?_).symm
    · have := hω.adLie0_mem x⁻¹ _ X.property
      exact this
    · rw [coe_adLie0]
      have := expA_conj_G d x⁻¹ ((X.val : ↥d.lieH0) : d.ambient)
      rw [show ((d.lieH0Incl X.val : ↥d.lieZero) : d.ambient) = ((X.val : ↥d.lieH0) : d.ambient) from
        rfl, this, ← hgS X]
      simp only [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv, inv_inv]
  unfold kernelK kernelLie
  exact integral_eq_integral_of_measure_image_eq hSm he hμ hg hφ hgφ

variable (ψ : NontrivialAddChar F)

/-- **The kernels agree near `1`** (Thesis Prop 12.4.1(i), BP (3.3.2) on `H`): for a small descent
neighbourhood `ω` and `f ∈ 𝒞_scusp` supported in `Ω = A_G(F)·Ω₀`,
`K(f, x) = ∫_{H(F)/A_{G,H}(F)} f(x⁻¹hx) ξ(h) dh = ∫_{𝔥⁰(F)} f_ω(x⁻¹Xx) ξ(X) dX = K^Lie(f_ω, x)`
for every `x ∈ G(F)`. -/
theorem kernelK_eq_kernelLie_liftLie (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ (d.AG : Set ↥d.G) * Ω₀ →
        ∀ x : ↥d.G, kernelK d ψ f x = d.kernelLie ψ (d.liftLie ω f) x := by
  obtain ⟨ω₀, hω₀, h⟩ := d.kernelK_eq_kernelLie_liftLie_forall hW hV χ
  exact ⟨ω₀, hω₀, fun ω Ω₀ hω hsmall => h ω Ω₀ hω hsmall ψ⟩

/-- **`f_ω` is strongly cuspidal** (Thesis §12.4, BP §3.3, §11.7; Waldspurger 2010 §8.2): for a
descent neighbourhood `ω` and `f ∈ 𝒞_scusp` supported in `Ω = A_G(F)·Ω₀`, `f_ω ∈ S_scusp(𝔤⁰(F))`
(the existential neighbourhood `ω₀` is only needed for `f_ω` to be a test function).

`f_ω` is a test function (`exists_isTestFn_liftLie`), and it suffices to show
`∫_{𝔲(F)} f_ω(X + N) dN = 0` for every proper parabolic `P = MU` and every `X ∈ ω ∩ 𝔭⁰(F)`
(`isLieScusp_liftLie_of_integral_eq_zero`).  This is `integral_liftLie_eq_zero`: with
`g = e^X ∈ P(F)` and `Ψ(N) = log(e^{−X} e^{X+N}) ∈ 𝔲(F)`, `f_ω(X + N) = f(g e^{Ψ(N)})`; `Ψ` is
continuous, injective
and triangular for the weight filtration of `𝔲`, so it carries `dN` to a multiple of `dN`; `exp`
carries `dN` to a multiple of `du`; and `∫_{U(F)} f(g u) du = 0`. -/
theorem isLieScusp_liftLie (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ (d.AG : Set ↥d.G) * Ω₀ →
        d.IsLieScusp (d.liftLie ω f) :=
  d.isLieScusp_liftLie_of_integral_eq_zero χ ⟨Set.univ, Filter.univ_mem,
    fun _ _ hω _ _ hf _ _ _ hP _ hXω hX μ _ =>
      d.integral_liftLie_eq_zero hω hf.1.continuous hf.2.2.2 hP hXω hX μ⟩

/-- **Thesis (12.1.13) torus by torus**, for a general quasi-character (with `j_G^H = 1` on a small
`ω`): for a small descent neighbourhood `ω`, `θ ∈ QC(G(F), χ)` vanishing on the regular set off
`A_G(F)·Ω₀`, and `θ'` on `𝔤⁰(F)` with `θ' = θ ∘ exp` on the regular points of `ω`, `θ' = 0` on
the regular points off `ω`, and a local expansion of `θ'` at every semisimple point of `ω`, for
every torus class `c` and every `s`,
`∫_{T(F)/A_{G,H}(F)} D^G(t)^{1/2} c_{θ,O_t}(t) Δ(t)^{s−1/2} dt
  = ∫_{𝔱⁰(F)} D^G(X)^{1/2} c_{θ',O_X}(X) Δ(X)^{s−1/2} dX`.

Proof: write `S = {X ∈ 𝔱⁰(F) | (X, X) ∈ ω}` and `e(X) = e^X A_{G,H}(F)` on `S`.  `e` is a
measurable embedding (continuous through the homeomorphism `ω ≃ Ω₀`, injective by
`exists_nhds_eq_of_expA_eq_mul_scalarsIn`) carrying the measure of `𝔱⁰(F)` to the probability
measure of `T(F)/A_{G,H}(F)`
(`measurableSet_image_and_measLieTorus_eq_probHaar_image_of_diagLie_conj_small`; this is where
`j_G^H = 1` enters), so `integral_eq_integral_of_measure_image_eq` applies:
* the group integrand vanishes off `e(S)`: if `(t, t) ∉ A_G(F)·Ω₀`, its germ vanishes
  (`gammaIntegrand_eq_zero_of_diag_notMem`); otherwise the coset of `t` is `e(X)` for some `X ∈ S`
  (`exists_nhds_exists_mem_lieTorus_of_diag_mem_AG_mul`); the integrand does not depend on the
  coset representative (`gammaIntegrand_out_mk_of_mem_QC`);
* the Lie integrand vanishes off `S` (`gammaIntegrandLie_eq_zero_of_notMem`, `ω` is closed);
* the integrands agree at `e^X` and `X ∈ S`
  (`exists_nhds_gammaIntegrand_eq_gammaIntegrandLie_of_eqOn`). -/
theorem exists_nhds_torusIntegral_eq_torusIntegralLie_of_eqOn (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ (d.AG : Set ↥d.G) * Ω₀ → θ g = 0) →
      ∀ θ' : ↥d.lieZero → ℂ,
        (∀ X ∈ ω, IsRegularSS d.lieZero (X : d.ambient) → ∀ g : ↥d.G,
          ((g : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) → θ g = θ' X) →
        (∀ X : ↥d.lieZero, X ∉ ω → IsRegularSS d.lieZero (X : d.ambient) → θ' X = 0) →
        (∀ X ∈ ω, IsSS F ((X : ↥d.lieZero) : d.ambient) →
          ∃ c, HasGermExpansionLie d.G d.lieZero d.bilin ψ θ' (X : d.ambient) c) →
        ∀ (c : GammaClass d) (s : ℝ),
          torusIntegral ψ d θ (Quot.out c).1 s = d.torusIntegralLie ψ θ' (Quot.out c).1 s := by
  classical
  obtain ⟨ωm, hωm, hmeas⟩ :=
    d.measurableSet_image_and_measLieTorus_eq_probHaar_image_of_diagLie_conj_small
  obtain ⟨ωi, hωi, hinj⟩ := d.exists_nhds_eq_of_expA_eq_mul_scalarsIn
  obtain ⟨ωs, hωs, hlog⟩ := d.exists_nhds_exists_mem_lieTorus_of_diag_mem_AG_mul hW hV
  obtain ⟨ωp, hωp, hpt⟩ := d.exists_nhds_gammaIntegrand_eq_gammaIntegrandLie_of_eqOn ψ hW hV χ
  have hfst : Continuous (Prod.fst : d.ambient → CliffordAlgebra d.QW) :=
    IsModuleTopology.continuous_of_linearMap
      (LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
  have hωi' : Prod.fst ⁻¹' ωi ∈ 𝓝 (0 : d.ambient) :=
    hfst.continuousAt.preimage_mem_nhds (by simpa using hωi)
  refine ⟨ωm ∩ Prod.fst ⁻¹' ωi ∩ ωs ∩ ωp,
    inter_mem (inter_mem (inter_mem hωm hωi') hωs) hωp,
    fun ω Ω₀ hω hsmall θ hθ h0 θ' hθθ' hoff hexp c s => ?_⟩
  have hsub : ∀ {U : Set d.ambient}, ωm ∩ Prod.fst ⁻¹' ωi ∩ ωs ∩ ωp ⊆ U →
      d.IsConjSmall U ω := fun hU Z hZ => by
    obtain ⟨g, Y, hY, e⟩ := hsmall Z hZ
    exact ⟨g, Y, hU hY, e⟩
  set T : d.GammaTorus := Quot.out c with hTdef
  obtain ⟨x, -, hxT⟩ := T.2
  have hpt' := hpt ω hω.isOpen (hsub fun _ h => h.2) θ hθ θ' hθθ' hexp T s
  obtain ⟨eh, heh⟩ := hω.exp_homeo
  -- `X ↦ (X, X)` from `𝔱⁰(F)` to `𝔤⁰(F)`, and `S = {X ∈ 𝔱⁰(F) | (X, X) ∈ ω}`
  let ι : ↥(d.lieTorus T.1) → ↥d.lieZero := fun X =>
    ⟨d.diagLie (X : CliffordAlgebra d.QW), d.diagLie_mem_lieZero X.2.1⟩
  have hdl : Continuous fun X : CliffordAlgebra d.QW => d.diagLie X :=
    continuous_id.prodMk (IsModuleTopology.continuous_of_linearMap
      (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)).toLinearMap)
  have hιc : Continuous ι := (hdl.comp continuous_subtypeVal).subtype_mk _
  set S : Set ↥(d.lieTorus T.1) := {X | ι X ∈ ω} with hSdef
  have hSm : MeasurableSet S := (hω.isOpen.preimage hιc).measurableSet
  -- `X ↦ e^X ∈ T(F)` on `S`
  let w : ↥S → ↥d.G := fun X => ((eh ⟨ι X.val, X.property⟩ : ↥Ω₀) : ↥d.G)
  have hw : ∀ X : ↥S, ((w X : d.ambientˣ) : d.ambient) =
      expA F (d.diagLie ((X.val : ↥(d.lieTorus T.1)) : CliffordAlgebra d.QW)) := fun X => heh _
  have htv : ∀ X : ↥S, (((d.fst (w X) : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW) = expA F ((X.val : ↥(d.lieTorus T.1)) : CliffordAlgebra d.QW) := by
    intro X
    rw [← val_fst, hw X]
    exact map_expA_of_ne_zero F (LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))
      (fun n => Prod.pow_fst _ n) (hw X ▸ Units.ne_zero _)
  have htT : ∀ X : ↥S, d.fst (w X) ∈ T.1 := by
    intro X
    have hm : ((X.val : ↥(d.lieTorus T.1)) : CliffordAlgebra d.QW) ∈
        d.lieTorus (d.torusOf x) := by
      rw [hxT]; exact X.val.2
    rw [← hxT]
    exact d.mem_torusOf_of_expA hm (htv X)
  let tS : ↥S → ↥T.1 := fun X => ⟨d.fst (w X), htT X⟩
  have htS : ∀ (X : ↥S) (t : ↥T.1), (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) :
      CliffordAlgebra d.QW) = expA F ((X.val : ↥(d.lieTorus T.1)) : CliffordAlgebra d.QW) →
      tS X = t := fun X t ht => Subtype.ext (Subtype.ext (Units.ext ((htv X).trans ht.symm)))
  let _ : MeasurableSpace (d.TorusQuot T.1) := borel _
  have _ : BorelSpace (d.TorusQuot T.1) := ⟨rfl⟩
  let e : ↥S → d.TorusQuot T.1 := fun X => ((tS X : ↥T.1) : d.TorusQuot T.1)
  have hec : Continuous e := by
    refine QuotientGroup.continuous_mk.comp (Continuous.subtype_mk ?_ _)
    exact d.continuous_fst.comp (continuous_subtypeVal.comp (eh.continuous.comp
      ((hιc.comp continuous_subtypeVal).subtype_mk _)))
  have himg : ∀ R : Set ↥S, e '' R = {q : d.TorusQuot T.1 | ∃ X ∈ Subtype.val '' R,
      ∃ t : ↥T.1, (((t : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) =
        expA F (X : CliffordAlgebra d.QW) ∧ q = (t : d.TorusQuot T.1)} := by
    intro R
    ext q
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X.val, ⟨X, hX, rfl⟩, tS X, htv X, rfl⟩
    · rintro ⟨_, ⟨X, hX, rfl⟩, t, ht, rfl⟩
      exact ⟨X, hX, by simp only [e, htS X t ht]⟩
  have hconjT : ∀ R : Set ↥S, ∀ X ∈ Subtype.val '' R, ∃ g : ↥d.G, ∃ Y ∈ ωm,
      d.diagLie (X : CliffordAlgebra d.QW) =
        ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) := by
    rintro R _ ⟨X, -, rfl⟩
    exact hsub (fun _ h => h.1.1.1) _ X.property
  have heinj : Function.Injective e := by
    intro X X' hXX
    have hci : ∀ Z : ↥S, ∃ g : ↥(GSpin d.QW), ∃ Y ∈ ωi,
        ((Z.val : ↥(d.lieTorus T.1)) : CliffordAlgebra d.QW) =
          ((g : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) * Y *
            (((g : (CliffordAlgebra d.QW)ˣ)⁻¹ : (CliffordAlgebra d.QW)ˣ) :
              CliffordAlgebra d.QW) := fun Z => by
      obtain ⟨g, Y, hY, hZY⟩ := hsub (fun _ h => h.1.1.2) _ Z.property
      refine ⟨d.fst g, Y.1, hY, ?_⟩
      have e := congrArg Prod.fst hZY
      rw [show (d.diagLie ((Z.val : ↥(d.lieTorus T.1)) : CliffordAlgebra d.QW)).1 =
        ((Z.val : ↥(d.lieTorus T.1)) : CliffordAlgebra d.QW) from rfl] at e
      rw [e, Prod.fst_mul, Prod.fst_mul, val_fst]
      congr 1
    exact Subtype.ext (Subtype.ext (hinj T.1 _ _ X.val.2.1 X'.val.2.1 (hci X) (hci X')
      (tS X) (tS X') (htv X) (htv X') hXX))
  have he : MeasurableEmbedding e :=
    { injective := heinj
      measurable := hec.measurable
      measurableSet_image' := fun R hR => by
        rw [himg]
        exact (hmeas T _ (hSm.subtype_image hR) (hconjT R)).1 }
  have hμ : ∀ R : Set ↥S, MeasurableSet R →
      probHaar (d.TorusQuot T.1) (e '' R) = d.measLieTorus T.1 (Subtype.val '' R) := by
    intro R hR
    rw [himg]
    exact (hmeas T _ (hSm.subtype_image hR) (hconjT R)).2.symm
  -- the group integrand vanishes off `e(S)`
  have hg : ∀ q ∉ Set.range e,
      gammaIntegrand ψ d θ T.1 s ((Quotient.out q : ↥T.1) : ↥(GSpin d.QW)) = 0 := by
    intro q hq
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
    rw [gammaIntegrand_out_mk_of_mem_QC ψ d hθ T.1 s t]
    refine d.gammaIntegrand_eq_zero_of_diag_notMem ψ hω.isInvariantClopen h0
      T.1 s _ fun hΩ => hq ?_
    obtain ⟨a, ha, w', hw', haw⟩ := hΩ
    obtain ⟨Y, hY⟩ := eh.surjective ⟨w', hw'⟩
    have hwY : ((w' : d.ambientˣ) : d.ambient) = expA F ((Y : ↥d.lieZero) : d.ambient) := by
      rw [← heh Y, hY]
    obtain ⟨g₀, Y₀, hY₀, hYY₀⟩ := hsmall _ Y.property
    obtain ⟨X, hXT, hdiag, t', ht', hq'⟩ := hlog T ((Y : ↥d.lieZero) : d.ambient)
      (Y : ↥d.lieZero).2 ⟨g₀, Y₀, hY₀.1.2, hYY₀⟩ a ha w' hwY t haw
    have hXS : (⟨X, hXT⟩ : ↥(d.lieTorus T.1)) ∈ S := by
      change ι ⟨X, hXT⟩ ∈ ω
      have : ι ⟨X, hXT⟩ = Y.val := Subtype.ext hdiag
      rw [this]; exact Y.property
    refine ⟨⟨⟨X, hXT⟩, hXS⟩, ?_⟩
    change ((tS ⟨⟨X, hXT⟩, hXS⟩ : ↥T.1) : d.TorusQuot T.1) = (t : d.TorusQuot T.1)
    rw [htS ⟨⟨X, hXT⟩, hXS⟩ t' ht', hq']
  -- the Lie integrand vanishes off `S`
  have hφ : ∀ X ∉ S, d.gammaIntegrandLie ψ θ' T.1 s X = 0 :=
    fun X hX => d.gammaIntegrandLie_eq_zero_of_notMem ψ hW hV hω.isClosed hoff T s X.2.1 hX
  -- the integrands agree along `e`
  have hgφ : ∀ X : ↥S, gammaIntegrand ψ d θ T.1 s
      ((Quotient.out (e X) : ↥T.1) : ↥(GSpin d.QW)) =
        d.gammaIntegrandLie ψ θ' T.1 s X.val := by
    intro X
    rw [show e X = ((tS X : ↥T.1) : d.TorusQuot T.1) from rfl,
      gammaIntegrand_out_mk_of_mem_QC ψ d hθ T.1 s (tS X)]
    exact hpt' _ X.val.2 X.property _ (htv X)
  unfold torusIntegral torusIntegralLie
  exact integral_eq_integral_of_measure_image_eq hSm he hμ hg hφ hgφ


/-- **(12.1.10) torus by torus** (Thesis Prop 12.1.1(iv), with `j_G^H = 1` on a small `ω`): for a
small descent neighbourhood `ω`, `f ∈ 𝒞_scusp` supported in `Ω = A_G(F)·Ω₀`, every torus class
`c` and every `s > 0`,
`∫_{T(F)/A_{G,H}(F)} D^G(t)^{1/2} c_{θ_f,O_t}(t) Δ(t)^{s−1/2} dt
  = ∫_{𝔱⁰(F)} D^G(X)^{1/2} c_{θ_F,O_X}(X) Δ(X)^{s−1/2} dX` with `F = f_ω`.

The case `θ = θ_f`, `θ' = θ_F` of `exists_nhds_torusIntegral_eq_torusIntegralLie_of_eqOn`:
`θ_f ∈ QC(G(F), χ)` (`thetaF_mem_QC`) vanishes on the regular set off `A_G(F)·Ω₀`
(`thetaF_eq_zero_of_support_subset`); `θ_F = θ_f ∘ exp` on the regular points of `ω` and `θ_F = 0`
on the regular points off `ω` (`thetaFLie_liftLie_eq`); `θ_F` has a local expansion at every
semisimple point (`exists_hasGermExpansionLie_thetaFLie`, `F` being strongly cuspidal by
`isLieScusp_liftLie`). -/
theorem torusIntegral_eq_torusIntegralLie_liftLie (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ (d.AG : Set ↥d.G) * Ω₀ →
        ∀ (c : GammaClass d) (s : ℝ), 0 < s →
          torusIntegral ψ d (thetaF d f) (Quot.out c).1 s =
            d.torusIntegralLie ψ (d.thetaFLie ψ (d.liftLie ω f)) (Quot.out c).1 s := by
  obtain ⟨ωg, hωg, hgen⟩ := d.exists_nhds_torusIntegral_eq_torusIntegralLie_of_eqOn ψ hW hV χ
  obtain ⟨ωt, hωt, htheta⟩ := d.thetaFLie_liftLie_eq ψ χ
  obtain ⟨ωc, hωc, hscusp⟩ := d.isLieScusp_liftLie hW hV χ
  refine ⟨ωg ∩ ωt ∩ ωc, inter_mem (inter_mem hωg hωt) hωc,
    fun ω Ω₀ hω hsmall f hf hsupp c s _ => ?_⟩
  have hθ'eq := htheta ω Ω₀ hω (hsmall.mono d fun _ h => h.1.2) f hf
  have hFs := hscusp ω Ω₀ hω (hsmall.mono d fun _ h => h.2) f hf hsupp
  exact hgen ω Ω₀ hω (hsmall.mono d fun _ h => h.1.1) (thetaF d f) (thetaF_mem_QC d χ hf)
    (thetaF_eq_zero_of_support_subset d χ hf hω.isInvariantClopen hsupp) _
    (fun Z hZ hZr g hg => by rw [hθ'eq Z hZr, d.liftLie_eq _ hZ hg])
    (fun Z hZ hZr => by rw [hθ'eq Z hZr, d.liftLie_of_notMem _ hZ])
    (fun Z _ hZss => d.exists_hasGermExpansionLie_thetaFLie ψ hW hV hFs Z.2 hZss) c s

/-! ## 3. Consequences of the slices -/

/-- **`J(f) = J^Lie(f_ω)`** (Thesis Prop 12.4.1(i)), from the kernel identity. -/
theorem distribJ_eq_distribJLie_liftLie {f : ↥d.G → ℂ} {ω : Set ↥d.lieZero}
    (hK : ∀ x : ↥d.G, kernelK d ψ f x = d.kernelLie ψ (d.liftLie ω f) x) :
    distribJ d ψ f = d.distribJLie ψ (d.liftLie ω f) := by
  unfold distribJ distribJLie
  simp_rw [hK]

/-- **`m_geom(θ) = m^Lie_geom(θ')`** as soon as `m_{geom,s}(θ) = m^Lie_{geom,s}(θ')` torus by torus
for every `s > 0` (Thesis Prop 12.1.1(iv)): both are limits as `s → 0⁺` of the same function. -/
theorem mGeom_eq_mGeomLie_of_torusIntegral {θ : ↥d.G → ℂ} {θ' : ↥d.lieZero → ℂ}
    (h : ∀ (c : GammaClass d) (s : ℝ), 0 < s →
      torusIntegral ψ d θ (Quot.out c).1 s = d.torusIntegralLie ψ θ' (Quot.out c).1 s) :
    mGeom ψ d θ = d.mGeomLie ψ θ' := by
  have hev : mGeomS ψ d θ =ᶠ[𝓝[>] (0 : ℝ)] d.mGeomLieS ψ θ' := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    unfold mGeomS mGeomLieS
    congr 1
    funext c
    rw [h c s hs]
  unfold mGeom mGeomLie limUnder
  rw [Filter.map_congr hev]

/-- **Thesis (12.1.13)** (BP Prop 11.2.1, proof, pp. 243–245), for a general quasi-character: for a
small descent neighbourhood `ω`, `θ ∈ QC(G(F), χ)` vanishing on the regular set off `A_G(F)·Ω₀`,
and `θ'` on `𝔤⁰(F)` with `θ' = θ ∘ exp` on the regular points of `ω`, `θ' = 0` on the regular
points off `ω`, and a local expansion of `θ'` at every semisimple point of `ω`,
`m_{geom,s}(θ) = m^Lie_{geom,s}(θ')` for every `s`.  The thesis writes
`m_{geom,s}(θ) = m^Lie_{geom,s}((j_G^H)^{1/2−s} θ_ω)`; here `j_G^H = 1` on the small `ω` (it is
absorbed in the measure identity behind `exists_nhds_torusIntegral_eq_torusIntegralLie_of_eqOn`),
and `θ'` is any function with the properties of `θ_ω` used in the proof. -/
theorem exists_nhds_mGeomS_eq_mGeomLieS_of_eqOn (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ (d.AG : Set ↥d.G) * Ω₀ → θ g = 0) →
      ∀ θ' : ↥d.lieZero → ℂ,
        (∀ X ∈ ω, IsRegularSS d.lieZero (X : d.ambient) → ∀ g : ↥d.G,
          ((g : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient) → θ g = θ' X) →
        (∀ X : ↥d.lieZero, X ∉ ω → IsRegularSS d.lieZero (X : d.ambient) → θ' X = 0) →
        (∀ X ∈ ω, IsSS F ((X : ↥d.lieZero) : d.ambient) →
          ∃ c, HasGermExpansionLie d.G d.lieZero d.bilin ψ θ' (X : d.ambient) c) →
        ∀ s : ℝ, mGeomS ψ d θ s = d.mGeomLieS ψ θ' s := by
  obtain ⟨ω₀, hω₀, h⟩ := d.exists_nhds_torusIntegral_eq_torusIntegralLie_of_eqOn ψ hW hV χ
  refine ⟨ω₀, hω₀, fun ω Ω₀ hω hsmall θ hθ h0 θ' hθθ' hoff hexp s => ?_⟩
  unfold mGeomS mGeomLieS
  congr 1
  funext c
  rw [h ω Ω₀ hω hsmall θ hθ h0 θ' hθθ' hoff hexp c s]

/-- **Thesis (12.1.13)** for `θ_ω = liftLie ω θ` (`θ_ω(X) = θ(e^X)` on `ω`, `0` off `ω`):
`m_{geom,s}(θ) = m^Lie_{geom,s}(θ_ω)` for `θ ∈ QC(G(F), χ)` vanishing on the regular set off
`A_G(F)·Ω₀`, assuming that `θ_ω` has a local expansion at every semisimple point of `ω` (which holds
for a quasi-character `θ_ω`; `j_G^H = 1` on the small `ω`). -/
theorem exists_nhds_mGeomS_eq_mGeomLieS_liftLie (hW : ¬ IsHypPlane d.QW)
    (hV : ¬ IsHypPlane d.QV) (χ : CentralCharOn d) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ θ ∈ QC d χ, (∀ g ∈ regularSet d.G d.lie, g ∉ (d.AG : Set ↥d.G) * Ω₀ → θ g = 0) →
        (∀ X ∈ ω, IsSS F ((X : ↥d.lieZero) : d.ambient) →
          ∃ c, HasGermExpansionLie d.G d.lieZero d.bilin ψ (d.liftLie ω θ) (X : d.ambient) c) →
        ∀ s : ℝ, mGeomS ψ d θ s = d.mGeomLieS ψ (d.liftLie ω θ) s := by
  obtain ⟨ω₀, hω₀, h⟩ := d.exists_nhds_mGeomS_eq_mGeomLieS_of_eqOn ψ hW hV χ
  exact ⟨ω₀, hω₀, fun ω Ω₀ hω hsmall θ hθ h0 hexp => h ω Ω₀ hω hsmall θ hθ h0 _
    (fun _ hX _ _ hg => (d.liftLie_eq θ hX hg).symm) (fun _ hX _ => d.liftLie_of_notMem θ hX)
    hexp⟩

/-- **Descent to the Lie algebra near `1`** (Thesis Prop 12.4.1(i), Prop 12.1.1(iv)), assembled from
the slices: `Ω = A_G(F)·exp(ω)` for a small descent neighbourhood `ω` and `F = f_ω`.  This is the
statement of `exists_lie_descent` (`TraceFormula/Lie.lean`). -/
theorem exists_lie_descent_of_slices (hW : ¬ IsHypPlane d.QW) (hV : ¬ IsHypPlane d.QV)
    (χ : CentralCharOn d) :
    ∃ Ω : Set ↥d.G, IsInvariantClopen d Ω ∧ (1 : ↥d.G) ∈ Ω ∧
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ Ω →
        ∃ F : ↥d.lieZero → ℂ, d.IsLieScusp F ∧ distribJ d ψ f = d.distribJLie ψ F ∧
          mGeom ψ d (thetaF d f) = d.mGeomLie ψ (d.thetaFLie ψ F) := by
  obtain ⟨ω₁, hω₁, hK⟩ := d.kernelK_eq_kernelLie_liftLie ψ hW hV χ
  obtain ⟨ω₂, hω₂, hS⟩ := d.isLieScusp_liftLie hW hV χ
  obtain ⟨ω₃, hω₃, hT⟩ := d.torusIntegral_eq_torusIntegralLie_liftLie ψ hW hV χ
  obtain ⟨ω, Ω₀, hω, hsmall⟩ :=
    d.exists_isLieDescentNbhd hW hV (Filter.inter_mem hω₁ (Filter.inter_mem hω₂ hω₃))
  refine ⟨(d.AG : Set ↥d.G) * Ω₀, hω.isInvariantClopen, hω.one_mem, fun f hf hs => ?_⟩
  refine ⟨d.liftLie ω f, hS ω Ω₀ hω (hsmall.of_inter_right.of_inter_left) f hf hs,
    d.distribJ_eq_distribJLie_liftLie ψ (hK ω Ω₀ hω hsmall.of_inter_left f hf hs),
    d.mGeom_eq_mGeomLie_of_torusIntegral ψ
      (hT ω Ω₀ hω (hsmall.of_inter_right.of_inter_right) f hf hs)⟩

end GGPData

end GSpinGGP
