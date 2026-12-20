/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieScuspIntegral
import GSpinGGP.TraceFormula.MeasH0Conj
import GSpinGGP.TraceFormula.LogAG
import GSpinGGP.Foundations.IntegralImage

/-!
# Descent of the kernel `K(f, x)` to `K^Lie(f_ω, x)` near `1` (Thesis Prop 12.4.1(i))

Split out of `TraceFormula/LieDescent.lean` so that convergence of `J^Lie` on `so(W) ⊕ so(V)`
(`TraceFormula/SOLieConvergent.lean`) does not depend on the torus slice
(`TraceFormula/TorusSliceAssembly.lean`).

* `GGPData.kernelK_eq_kernelLie_liftLie_forall`: `K(f, x) = K^Lie(f_ω, x)` near `1`, uniformly
  in the additive character `ψ`;
* `GGPData.kernelK_eq_kernelLie_liftLie`: the same for a fixed `ψ`.
-/

noncomputable section

open MeasureTheory Topology Filter

open scoped Pointwise

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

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
  have hgS : ∀ X : ↥S,
      ((gS X : d.ambientˣ) : d.ambient) = expA F ((X.val : ↥d.lieH0) : d.ambient) :=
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
    exact Subtype.ext (Subtype.ext (hinj _ _ (d.lieH0_le_lie0 X.val.property)
      (d.lieH0_le_lie0 X'.val.property)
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
      rw [show ((d.lieH0Incl X.val : ↥d.lieZero) : d.ambient) =
          ((X.val : ↥d.lieH0) : d.ambient) from rfl, this, ← hgS X]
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

end GGPData

end GSpinGGP
