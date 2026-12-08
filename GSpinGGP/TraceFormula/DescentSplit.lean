/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.FixCentralizerProduct
import GSpinGGP.TraceFormula.JHatSelfDual
import GSpinGGP.TraceFormula.ZeroOrbitAux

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

end GGPData

end GSpinGGP
