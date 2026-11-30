/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentNbhd

/-!
# The lift `f ↦ f_ω` from `G` to `𝔤⁰` near `1` (Thesis §12.4)

For a descent neighbourhood `ω` of `0` in `𝔤⁰(F)` (`TraceFormula/DescentNbhd.lean`) and a function
`f` on `G(F)`, `f_ω(X) = f(e^X)` on `ω` and `0` off `ω` (`liftLie`).  This file proves that `f_ω` is
a test function for small `ω` (`exists_isTestFn_liftLie`) and reduces the strong cuspidality of
`f_ω` to the vanishing of `∫_{𝔲(F)} f_ω(X + N) dN` for `X ∈ ω ∩ 𝔭⁰(F)`
(`isLieScusp_liftLie_of_integral_eq_zero`).  The slices of the descent, which use these, are in
`TraceFormula/LieDescent.lean`.
-/

noncomputable section

open MeasureTheory Topology Filter

open scoped Pointwise

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-! ## 1. Descent neighbourhoods and the lift `f ↦ f_ω` -/

open Classical in
/-- **`f_ω`** (Thesis §12.4): `f_ω(X) = f(e^X)` for `X ∈ ω` (when `e^X ∈ G(F)`), `0` otherwise. -/
def liftLie (ω : Set ↥d.lieZero) (f : ↥d.G → ℂ) (X : ↥d.lieZero) : ℂ :=
  if h : X ∈ ω ∧ ∃ g : ↥d.G, ((g : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient)
  then f h.2.choose else 0

theorem liftLie_eq {ω : Set ↥d.lieZero} (f : ↥d.G → ℂ) {X : ↥d.lieZero} (hX : X ∈ ω) {g : ↥d.G}
    (hg : ((g : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient)) :
    d.liftLie ω f X = f g := by
  classical
  have h : X ∈ ω ∧ ∃ g : ↥d.G, ((g : d.ambientˣ) : d.ambient) =
      expA F ((X : ↥d.lieZero) : d.ambient) := ⟨hX, g, hg⟩
  unfold liftLie
  rw [dite_eq_left_of_eq_true (eq_true h)]
  congr 1
  exact Subtype.ext (Units.ext (h.2.choose_spec.trans hg.symm))

theorem liftLie_of_notMem {ω : Set ↥d.lieZero} (f : ↥d.G → ℂ) {X : ↥d.lieZero} (hX : X ∉ ω) :
    d.liftLie ω f X = 0 := by
  classical
  unfold liftLie
  rw [dite_eq_right_of_eq_false (eq_false (fun h => hX h.1))]

/-! ## 1b. `f_ω` is a test function -/

/-- `liftLie ω f` is locally constant when `ω` is a descent neighbourhood and `f` is locally
constant: on the clopen `ω` it is `f ∘ exp`, off `ω` it is `0`. -/
theorem IsLieDescentNbhd.isLocallyConstant_liftLie {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G}
    (hω : d.IsLieDescentNbhd ω Ω₀) {f : ↥d.G → ℂ} (hf : IsLocallyConstant f) :
    IsLocallyConstant (d.liftLie ω f) := by
  obtain ⟨e, he⟩ := hω.exp_homeo
  set φ : ↥ω → ℂ := fun X => f ((e X : ↥Ω₀) : ↥d.G) with hφ
  have hφc : IsLocallyConstant φ :=
    hf.comp_continuous (continuous_subtypeVal.comp e.continuous)
  have hlift : ∀ X : ↥ω, d.liftLie ω f X = φ X := fun X => d.liftLie_eq f X.2 (he X)
  rw [IsLocallyConstant.iff_exists_open]
  intro X
  by_cases hX : X ∈ ω
  · refine ⟨Subtype.val '' {v : ↥ω | φ v = φ ⟨X, hX⟩},
      hω.isOpen.isOpenMap_subtypeVal _ (hφc.isOpen_fiber _), ⟨⟨X, hX⟩, rfl, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [hlift v, hlift ⟨X, hX⟩]
    exact hv
  · refine ⟨ωᶜ, hω.isClosed.isOpen_compl, hX, fun X' hX' => ?_⟩
    rw [d.liftLie_of_notMem f hX', d.liftLie_of_notMem f hX]

/-- **`f_ω` is compactly supported** for `f` compactly supported modulo `A_G(F)`, when `ω` is
closed in `𝔤⁰(F)`, `exp` is a homeomorphism of `ω` onto some `Ω₀ ⊆ G(F)`, and `ω ⊆ ω₀^{G(F)}` for
a small `ω₀` (no openness of `ω` is needed).  Choose `ω₀` inside a neighbourhood `O` with `O ∩ 𝔤 ⊆ ω₁` for a good
neighbourhood `ω₁` (`waldspurger_goodNbhd_one`), so that `ω ⊆ ω₁` and `Ω₀ = exp(ω)` is closed in
`G(F)` (a closed subset of `ω₁` carried by the homeomorphism onto the closed `exp(ω₁)`), and with
`H_G(e^Y) = 0` for `Y ∈ ω₀`.  If `e^X = a c` with `X ∈ ω`, `a ∈ A_G(F)` and `c` in a compact `C`, then
`H_G(a) = −H_G(c)` takes finitely many values, so `a` lies in a compact set
(`isCompact_AG_inter_hcG_mem`) and `e^X` in a compact subset of the closed set `Ω₀`. -/
theorem exists_hasCompactSupport_liftLie :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G), IsClosed ω →
      (∃ e : ↥ω ≃ₜ ↥Ω₀, ∀ X : ↥ω,
        ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
          expA F ((X : ↥d.lieZero) : d.ambient)) → d.IsConjSmall ω₀ ω →
        ∀ f : ↥d.G → ℂ, HasCompactSupportModAG d f → HasCompactSupport (d.liftLie ω f) := by
  have := t2Space_of_moduleTopology F d.ambient
  obtain ⟨ω₁, Ω₁, -, h0ω₁, hω₁o, -, hω₁inv, -, -, hΩ₁c, -, ⟨e₁, he₁⟩, -⟩ :=
    waldspurger_goodNbhd_one d Filter.univ_mem
  obtain ⟨O, hO, hOω₁⟩ := d.exists_nhds_of_isOpen_lie hω₁o h0ω₁
  have hH := eventually_mem_of_eq_mul_expA d 1
    (d.isLocallyConstant_hcG.isOpen_fiber (d.hcG 1)) rfl
  refine ⟨O ∩ {Y | ∀ y : ↥d.G, ((y : d.ambientˣ) : d.ambient) =
      (((1 : ↥d.G) : d.ambientˣ) : d.ambient) * expA F Y → d.hcG y = d.hcG 1},
    inter_mem hO hH, fun ω Ω₀ hωc hexp hsmall f hfC => ?_⟩
  obtain ⟨e, he⟩ := hexp
  have hval : ∀ (X : ↥ω) (g : ↥d.G), ((g : d.ambientˣ) : d.ambient) =
      expA F ((X : ↥d.lieZero) : d.ambient) → g = (e X : ↥d.G) :=
    fun X g hg => Subtype.ext (Units.ext (hg.trans (he X).symm))
  -- every element of `ω` is a conjugate `h Y h⁻¹` of some `Y ∈ ω₀ ∩ 𝔤⁰`
  have hconj : ∀ X : ↥ω, ∃ (h : ↥d.G) (Y : d.ambient), Y ∈ O ∧
      (∀ y : ↥d.G, ((y : d.ambientˣ) : d.ambient) =
        (((1 : ↥d.G) : d.ambientˣ) : d.ambient) * expA F Y → d.hcG y = d.hcG 1) ∧ Y ∈ d.lie ∧
      ((X : ↥d.lieZero) : d.ambient) =
        ((h : d.ambientˣ) : d.ambient) * Y * ((h⁻¹ : d.ambientˣ) : d.ambient) := by
    intro X
    obtain ⟨h, Y, ⟨hYO, hYH⟩, hXY⟩ := hsmall X X.2
    refine ⟨h, Y, hYO, hYH, ?_, hXY⟩
    have := d.conj_mem_lie0 h⁻¹ (d.mem_lieZero.1 (X : ↥d.lieZero).2)
    rw [hXY] at this
    exact d.lie0_le_lie (by simpa [mul_assoc] using this)
  -- `ω ⊆ ω₁`
  have hsub : ∀ X : ↥ω, ((X : ↥d.lieZero) : d.ambient) ∈ ω₁ := by
    intro X
    obtain ⟨h, Y, hYO, -, hYl, hXY⟩ := hconj X
    rw [hXY]; exact hω₁inv h _ (hOω₁ _ hYO hYl)
  -- `H_G(e^X) = 0` on `ω`
  have hH1 : ∀ X : ↥ω, d.hcG (e X : ↥d.G) = d.hcG 1 := by
    intro X
    obtain ⟨h, Y, -, hYH, -, hXY⟩ := hconj X
    have hy : (((h⁻¹ * (e X : ↥d.G) * h : ↥d.G) : d.ambientˣ) : d.ambient) =
        (((1 : ↥d.G) : d.ambientˣ) : d.ambient) * expA F Y := by
      simp only [Subgroup.coe_inv, Units.val_mul, OneMemClass.coe_one, Units.val_one,
        one_mul, Subgroup.coe_mul]
      rw [he X, hXY, expA_conj_G d h Y]
      simp [mul_assoc]
    have := hYH _ hy
    rwa [show h⁻¹ * (e X : ↥d.G) * h = h⁻¹ * (e X : ↥d.G) * h⁻¹⁻¹ by rw [inv_inv],
      d.hcG_conj] at this
  -- `Ω₀` is closed in `G(F)`
  have hΩ₀c : IsClosed Ω₀ := by
    set L : Set d.ambient := Subtype.val '' ω
    have hL : IsClosed L :=
      d.isClosed_lieZero.isClosedEmbedding_subtypeVal.isClosedMap ω hωc
    have heq : Ω₀ = Subtype.val '' (e₁ '' {Y : ↥ω₁ | (Y : d.ambient) ∈ L}) := by
      ext g
      constructor
      · intro hg
        set X := e.symm ⟨g, hg⟩
        refine ⟨e₁ ⟨_, hsub X⟩, ⟨⟨_, hsub X⟩, ⟨(X : ↥d.lieZero), X.2, rfl⟩, rfl⟩, ?_⟩
        have h1 := hval X (e₁ ⟨_, hsub X⟩) (he₁ _)
        rw [h1]; simp [X]
      · rintro ⟨_, ⟨Y, ⟨X, hX, hXY⟩, rfl⟩, rfl⟩
        have h1 := hval ⟨X, hX⟩ (e₁ Y) (by rw [he₁, ← hXY])
        rw [h1]; exact (e ⟨X, hX⟩).2
    rw [heq]
    exact hΩ₁c.isClosedEmbedding_subtypeVal.isClosedMap _
      (e₁.isClosed_image.2 (hL.preimage continuous_subtypeVal))
  -- the compact set
  obtain ⟨C, hC, hfC⟩ := hfC
  set R : Set HCVal := (fun s => s⁻¹) '' (d.hcG '' C)
  have hKA := d.isCompact_AG_inter_hcG_mem ((d.finite_image_hcG hC).image _ : R.Finite)
  have hKC : IsCompact (((d.AG : Set ↥d.G) ∩ {g | d.hcG g ∈ R}) * C) := hKA.mul hC
  have hKω : IsCompact (e ⁻¹' {g : ↥Ω₀ | (g : ↥d.G) ∈
      ((d.AG : Set ↥d.G) ∩ {g | d.hcG g ∈ R}) * C}) :=
    e.isCompact_preimage.2 (hΩ₀c.isClosedEmbedding_subtypeVal.isCompact_preimage hKC)
  refine HasCompactSupport.intro (hKω.image continuous_subtypeVal) fun X hX => ?_
  by_contra hne
  by_cases hXω : X ∈ ω
  · rw [d.liftLie_eq f hXω (he ⟨X, hXω⟩)] at hne
    obtain ⟨a, ha, c, hc, hac⟩ := hfC (Function.mem_support.2 hne)
    refine hX ⟨⟨X, hXω⟩, ?_, rfl⟩
    refine ⟨a, ⟨ha, (d.hcG c), ⟨c, hc, rfl⟩, ?_⟩, c, hc, hac⟩
    have h1 := hH1 ⟨X, hXω⟩
    rw [← hac, map_mul, map_one] at h1
    exact (eq_inv_of_mul_eq_one_left h1).symm
  · exact hne (d.liftLie_of_notMem f hXω)

/-- **`f_ω` is a test function** (locally constant and compactly supported) for `f` locally
constant and compactly supported modulo `A_G(F)`, when `ω` is a descent neighbourhood inside
`ω₀^{G(F)}` for a small `ω₀`: `IsLieDescentNbhd.isLocallyConstant_liftLie` and
`exists_hasCompactSupport_liftLie`. -/
theorem exists_isTestFn_liftLie :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
        ∀ f : ↥d.G → ℂ, IsLocallyConstant f → HasCompactSupportModAG d f →
          IsTestFn (d.liftLie ω f) := by
  obtain ⟨ω₀, hω₀, h⟩ := d.exists_hasCompactSupport_liftLie
  exact ⟨ω₀, hω₀, fun ω Ω₀ hω hsmall f hf hfC =>
    ⟨IsLieDescentNbhd.isLocallyConstant_liftLie d hω hf,
      h ω Ω₀ hω.isClosed hω.exp_homeo hsmall f hfC⟩⟩

end GGPData

/-! ## 1c. Reductions for strong cuspidality on `𝔤⁰` -/

section FlagLie

variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- `𝔫_F ⊆ 𝔭⁰_F`: a flag-raising element of `so(V)` stabilizes the flag. -/
theorem lieFlagUnip_le_lieFlagStab {Q : QuadraticForm F V} (Fl : IsotropicFlag Q) :
    lieFlagUnip Fl ≤ lieFlagStab Fl := by
  rintro X ⟨hX0, hX1, -⟩
  refine ⟨hX0, fun i v hv => ?_⟩
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [Fl.sub_zero, Submodule.mem_bot] at hv
    subst hv
    simp
  · exact Fl.strictMono.monotone (Fin.castSucc_le_succ j) (hX1 j v hv)

end FlagLie

namespace GGPData

variable (d : GGPData F)

/-- `𝔲 ⊆ 𝔭⁰`. -/
theorem lieUnip_le_liePar (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    d.lieUnip FW FV ≤ d.liePar FW FV := by
  rintro X ⟨h0, h1, h2⟩
  exact ⟨h0, lieFlagUnip_le_lieFlagStab FW h1, lieFlagUnip_le_lieFlagStab FV h2⟩

/-- **The integrability half of `IsLieScusp`**: for a test function `f` on `𝔤⁰(F)` and
`X ∈ 𝔤⁰(F)`, `N ↦ f(X + N)` is integrable on `𝔲(F)` for every Haar measure (it is locally constant
and compactly supported, `N ↦ X + N` being a closed embedding). -/
theorem integrable_lieUnip_of_isTestFn {f : ↥d.lieZero → ℂ} (hf : IsTestFn f)
    (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (X : ↥d.lieZero)
    (μ : Measure ↥(d.lieUnip FW FV)) [μ.IsAddHaarMeasure] :
    Integrable (fun N : ↥(d.lieUnip FW FV) =>
      f ⟨(X : d.ambient) + N, d.lie0.add_mem X.2 (d.lieUnip_le_lie0 FW FV N.2)⟩) μ := by
  have := t2Space_of_moduleTopology F d.ambient
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have : ContinuousSMul F d.ambient := IsModuleTopology.toContinuousSMul F d.ambient
  have : BorelSpace ↥(d.lieUnip FW FV) := ⟨rfl⟩
  set φ : ↥(d.lieUnip FW FV) → ↥d.lieZero :=
    fun N => ⟨(X : d.ambient) + N, d.lie0.add_mem X.2 (d.lieUnip_le_lie0 FW FV N.2)⟩ with hφ
  have hU : IsClosed (d.lieUnip FW FV : Set d.ambient) :=
    Submodule.isClosed_of_finiteDimensional _
  have hcomp : IsClosedEmbedding ((Subtype.val : ↥d.lieZero → d.ambient) ∘ φ) :=
    (Homeomorph.addLeft (X : d.ambient)).isClosedEmbedding.comp hU.isClosedEmbedding_subtypeVal
  have hφe : IsClosedEmbedding φ :=
    (IsClosedEmbedding.of_comp_iff d.isClosed_lieZero.isClosedEmbedding_subtypeVal).1 hcomp
  exact (hf.1.continuous.comp hφe.continuous).integrable_of_hasCompactSupport
    (hf.2.comp_isClosedEmbedding hφe)

/-- **Reduction of `IsLieScusp` to points of a set containing the support**: a test function `f`
on `𝔤⁰(F)` supported in `ω` is strongly cuspidal as soon as `∫_{𝔲(F)} f(X + N) dN = 0` for every
proper parabolic and every `X ∈ ω ∩ 𝔭⁰(F)`.  For another `X ∈ 𝔭⁰(F)`, either `X + 𝔲(F)` misses `ω`
and the integrand vanishes, or `X + N₀ ∈ ω` for some `N₀ ∈ 𝔲(F)`, and translating by `N₀`
(`𝔲 ⊆ 𝔭⁰`, invariance of `dN`) gives the integral at `X + N₀`. -/
theorem isLieScusp_of_integral_eq_zero {f : ↥d.lieZero → ℂ} (hf : IsTestFn f)
    {ω : Set ↥d.lieZero} (hsupp : Function.support f ⊆ ω)
    (h : ∀ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV), d.IsProperFlagPair FW FV →
      ∀ X ∈ ω, (X : d.ambient) ∈ d.liePar FW FV →
        ∀ μ : Measure ↥(d.lieUnip FW FV), μ.IsAddHaarMeasure →
          ∫ N : ↥(d.lieUnip FW FV),
            f ⟨(X : d.ambient) + N, d.lie0.add_mem X.2 (d.lieUnip_le_lie0 FW FV N.2)⟩ ∂μ = 0) :
    d.IsLieScusp f := by
  refine ⟨hf, fun FW FV hP X hX μ hμ => ⟨d.integrable_lieUnip_of_isTestFn hf FW FV X μ, ?_⟩⟩
  have := isTopologicalRing_of_moduleTopology F d.ambient
  have : BorelSpace ↥(d.lieUnip FW FV) := ⟨rfl⟩
  by_cases hex : ∃ N₀ : ↥(d.lieUnip FW FV),
      (⟨(X : d.ambient) + N₀, d.lie0.add_mem X.2 (d.lieUnip_le_lie0 FW FV N₀.2)⟩ :
        ↥d.lieZero) ∈ ω
  · obtain ⟨N₀, hN₀⟩ := hex
    have hX' : ((X : d.ambient) + N₀) ∈ d.liePar FW FV :=
      add_mem hX (d.lieUnip_le_liePar FW FV N₀.2)
    have h0 := h FW FV hP _ hN₀ hX' μ hμ
    rw [← integral_add_right_eq_self _ N₀]
    refine Eq.trans ?_ h0
    refine integral_congr_ae (Filter.Eventually.of_forall fun N => ?_)
    simp only [Submodule.coe_add]
    congr 2
    abel
  · simp only [not_exists] at hex
    have hz : (fun N : ↥(d.lieUnip FW FV) =>
        f ⟨(X : d.ambient) + N, d.lie0.add_mem X.2 (d.lieUnip_le_lie0 FW FV N.2)⟩) = 0 :=
      funext fun N => Function.notMem_support.1 fun hs => hex N (hsupp hs)
    rw [hz, Pi.zero_def, integral_zero]

/-- `supp f_ω ⊆ ω`. -/
theorem support_liftLie_subset (ω : Set ↥d.lieZero) (f : ↥d.G → ℂ) :
    Function.support (d.liftLie ω f) ⊆ ω := fun _ hX =>
  by_contra fun h => hX (d.liftLie_of_notMem f h)

/-- **Reduction of `isLieScusp_liftLie` to the vanishing at points of `ω`**: the conclusion of
`isLieScusp_liftLie` follows from `∫_{𝔲(F)} f_ω(X + N) dN = 0` for every proper parabolic and every
`X ∈ ω ∩ 𝔭⁰(F)`, by `exists_isTestFn_liftLie`, `supp f_ω ⊆ ω` and
`isLieScusp_of_integral_eq_zero`.  The neighbourhood `ω₀` of the conclusion is the intersection of
the one in the hypothesis with that of `exists_isTestFn_liftLie`, the only place where smallness
of `ω` enters the reduction. -/
theorem isLieScusp_liftLie_of_integral_eq_zero (χ : CentralCharOn d)
    (h : ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ (d.AG : Set ↥d.G) * Ω₀ →
        ∀ (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV), d.IsProperFlagPair FW FV →
          ∀ X ∈ ω, (X : d.ambient) ∈ d.liePar FW FV →
            ∀ μ : Measure ↥(d.lieUnip FW FV), μ.IsAddHaarMeasure →
              ∫ N : ↥(d.lieUnip FW FV), d.liftLie ω f
                ⟨(X : d.ambient) + N, d.lie0.add_mem X.2 (d.lieUnip_le_lie0 FW FV N.2)⟩ ∂μ = 0) :
    ∃ ω₀ ∈ 𝓝 (0 : d.ambient), ∀ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      d.IsLieDescentNbhd ω Ω₀ → d.IsConjSmall ω₀ ω →
      ∀ f ∈ ScuspTestFn d χ, Function.support f ⊆ (d.AG : Set ↥d.G) * Ω₀ →
        d.IsLieScusp (d.liftLie ω f) := by
  obtain ⟨ω₁, hω₁, hT⟩ := d.exists_isTestFn_liftLie
  obtain ⟨ω₂, hω₂, hI⟩ := h
  refine ⟨ω₁ ∩ ω₂, Filter.inter_mem hω₁ hω₂, fun ω Ω₀ hω hsmall f hf hs => ?_⟩
  exact d.isLieScusp_of_integral_eq_zero
    (hT ω Ω₀ hω hsmall.of_inter_left f hf.1 hf.2.2.1) (d.support_liftLie_subset ω f)
    (hI ω Ω₀ hω hsmall.of_inter_right f hf hs)

end GGPData

end GSpinGGP
