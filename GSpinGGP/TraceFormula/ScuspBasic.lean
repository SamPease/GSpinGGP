/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.Interface
import GSpinGGP.TraceFormula.StronglyCuspidal
import GSpinGGP.GGP.Contraction

/-!
# Cutting and gluing over invariant clopen sets

General lemmas on quasi-characters and strongly cuspidal functions on `G(F)`, used for
Beuzart-Plessis, Astérisque 418, Cor 5.7.2(i) = Thesis Cor 4.8.3(i) (`TraceFormula/Scusp.lean`).

* `isQuasiCharacter_mul_of_isLocallyConstant`: a quasi-character times a locally constant invariant
  function is a quasi-character; `isQuasiCharacter_indicator` is the case of `1_Ω`, `Ω` invariant
  clopen.
* `IsInvariantClopen.conj_mem_iff`, `IsInvariantClopen.AG_mul_mem_iff`, `IsInvariantClopen.compl`:
  invariant clopen sets.
* `mem_mul_parabolicU_iff`: invariant clopen sets are saturated along unipotent radicals.
* `LitTF.scuspSurjOn_empty`, `LitTF.scuspSurjOn_union`: gluing of `ScuspSurjOn` along an invariant
  clopen set.
* `thetaF_eq_zero_of_support_subset`: `θ_f` vanishes off an invariant clopen set containing
  `supp f`.
-/

noncomputable section

open MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. Quasi-characters and invariant clopen sets -/

section ExpHelper

variable {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A]
  [IsModuleTopology F A]

/-- **Local constancy transported along `x e^X`** (from `eventually_mul_expA_mem`): if `θ` is
constant near `x` in `G(F)`, then `θ(y) = θ(x)` whenever `y = x e^X` with `X` in a neighbourhood
of `0` (the topology of `G(F) ⊆ Aˣ` is that of `A × Aᵐᵒᵖ` via `(y, y⁻¹)`; `e^{-X} x⁻¹` is the
inverse of `x e^X`). -/
theorem exists_nhds_zero_mul_expA_of_eventually {G : Subgroup Aˣ} {θ : ↥G → ℂ} {x : ↥G}
    (hθ : ∀ᶠ y in 𝓝 x, θ y = θ x) :
    ∃ ω ∈ 𝓝 (0 : A), ∀ X ∈ ω, ∀ y : ↥G,
      ((y : Aˣ) : A) = ((x : Aˣ) : A) * expA F X → θ y = θ x := by
  obtain ⟨U, hU, hUθ⟩ := hθ.exists_mem
  exact ⟨_, eventually_mul_expA_mem F hU, fun X hX y hy => hUθ y (hX y hy)⟩

end ExpHelper

/-- The indicator of an open and closed set times a locally constant function is locally
constant (Mathlib's `LocallyConstant.indicator`). -/
theorem isLocallyConstant_indicator_of_isClopen {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsClopen s) {f : X → ℂ} (hf : IsLocallyConstant f) : IsLocallyConstant (s.indicator f) :=
  (LocallyConstant.indicator ⟨f, hf⟩ hs).isLocallyConstant

section Helpers

variable (d : GGPData F)

/-- **A quasi-character times a locally constant invariant function is a quasi-character** (Thesis
§4.1.1: "if `θ` is a quasi-character and `f ∈ C^∞(ω)^G` then `fθ` is a quasi-character"; BP §4.1).
At a semisimple `x`, `κ` is constant on `x e^ω` for `ω` small, so the germs are multiplied by
`κ(x)`. -/
theorem isQuasiCharacter_mul_of_isLocallyConstant (ψ : NontrivialAddChar F) {κ θ : ↥d.G → ℂ}
    (hκ : IsLocallyConstant κ) (hconj : ∀ x g : ↥d.G, κ (x * g * x⁻¹) = κ g)
    (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ) :
    IsQuasiCharacter d.G d.lie d.bilin ψ (fun g => κ g * θ g) := by
  refine ⟨fun g y hy => ?_, fun x hx => ?_⟩
  · simp only [hconj g y, hθ.1 g y hy]
  · obtain ⟨c, hfin, ω, hω, hexp⟩ := hθ.2 x hx
    obtain ⟨ω', hω', hκω⟩ :=
      exists_nhds_zero_mul_expA_of_eventually (F := F) (hκ.eventually_eq x)
    refine ⟨fun O => κ x * c O, hfin.subset fun O hO => ?_, ω ∩ ω', inter_mem hω hω',
      fun X hX hXc hXr y hy => ?_⟩
    · exact fun h => hO (by simp [h])
    · dsimp only
      rw [hκω X hX.2 y hy, hexp X hX.1 hXc hXr y hy, mul_finsum]
      simp only [mul_assoc]

variable {d}

theorem IsInvariantClopen.isClopen {Ω : Set ↥d.G} (hΩ : IsInvariantClopen d Ω) : IsClopen Ω :=
  ⟨hΩ.2.1, hΩ.1⟩

theorem IsInvariantClopen.conj_mem_iff {Ω : Set ↥d.G} (hΩ : IsInvariantClopen d Ω) (x g : ↥d.G) :
    x * g * x⁻¹ ∈ Ω ↔ g ∈ Ω := by
  refine ⟨fun h => ?_, hΩ.2.2.1 x g⟩
  have := hΩ.2.2.1 x⁻¹ _ h
  rwa [show x⁻¹ * (x * g * x⁻¹) * x⁻¹⁻¹ = g by group] at this

theorem IsInvariantClopen.inv_conj_mem_iff {Ω : Set ↥d.G} (hΩ : IsInvariantClopen d Ω)
    (x g : ↥d.G) : x⁻¹ * g * x ∈ Ω ↔ g ∈ Ω := by
  simpa using hΩ.conj_mem_iff x⁻¹ g

theorem IsInvariantClopen.AG_mul_mem_iff {Ω : Set ↥d.G} (hΩ : IsInvariantClopen d Ω) (a : ↥d.AG)
    (g : ↥d.G) : (a : ↥d.G) * g ∈ Ω ↔ g ∈ Ω := by
  refine ⟨fun h => ?_, hΩ.2.2.2 a g⟩
  have := hΩ.2.2.2 a⁻¹ _ h
  simpa using this

/-- The complement of an invariant clopen set is an invariant clopen set. -/
theorem IsInvariantClopen.compl {Ω : Set ↥d.G} (hΩ : IsInvariantClopen d Ω) :
    IsInvariantClopen d Ωᶜ :=
  ⟨hΩ.2.1.isOpen_compl, hΩ.1.isClosed_compl, fun x g hg => mt (hΩ.conj_mem_iff x g).1 hg,
    fun a g hg => mt (hΩ.AG_mul_mem_iff a g).1 hg⟩

variable (d) in
/-- **Invariant clopen cutoffs preserve quasi-characters**: `1_Ω θ` is a quasi-character when `θ`
is and `Ω` is invariant clopen (`1_Ω` is locally constant and invariant,
`isQuasiCharacter_mul_of_isLocallyConstant`). -/
theorem isQuasiCharacter_indicator (ψ : NontrivialAddChar F) {Ω : Set ↥d.G}
    (hΩ : IsInvariantClopen d Ω) {θ : ↥d.G → ℂ} (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ) :
    IsQuasiCharacter d.G d.lie d.bilin ψ (Ω.indicator θ) := by
  have he : Ω.indicator θ = fun g => Ω.indicator (fun _ => (1 : ℂ)) g * θ g := by
    funext g
    by_cases hg : g ∈ Ω
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, one_mul]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_mul]
  rw [he]
  refine isQuasiCharacter_mul_of_isLocallyConstant d ψ
    (isLocallyConstant_indicator_of_isClopen hΩ.isClopen (IsLocallyConstant.const 1))
    (fun x g => ?_) hθ
  by_cases hg : g ∈ Ω
  · rw [Set.indicator_of_mem hg, Set.indicator_of_mem ((hΩ.conj_mem_iff x g).2 hg)]
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (mt (hΩ.conj_mem_iff x g).1 hg)]

variable (d)

/-- **Invariant clopen sets are saturated along unipotent radicals** (only invariance and `Ω` open
and closed are used, not complete invariance as in BP §3.1).  For `p ∈ P(F)` and `u ∈ U(F)`, a
cocharacter of the split centre of a Levi subgroup `M` of `P` contracting `U`, lifted to `GSpin`
(`exists_tendsto_conj_flagStab`, factor by factor), gives `a_k ∈ A_G(F)` and `C_k ∈ G(F)` with
`a_k C_k (p u) C_k⁻¹ → L` for a limit `L` independent of `u` (so also `a_k C_k p C_k⁻¹ → L`).  As
`Ω` is invariant and `A_G(F)`-stable, `a_k C_k x C_k⁻¹ ∈ Ω ↔ x ∈ Ω`; `Ω` closed gives `L ∈ Ω` from
`p ∈ Ω` (or `p u ∈ Ω`), and `Ω` open then gives `p u ∈ Ω` (or `p ∈ Ω`). -/
theorem mem_mul_parabolicU_iff {Ω : Set ↥d.G} (hΩ : IsInvariantClopen d Ω)
    (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) {p : ↥d.G}
    (hp : p ∈ d.parabolicP FW FV) {u : ↥d.G} (hu : u ∈ d.parabolicU FW FV) :
    p * u ∈ Ω ↔ p ∈ Ω := by
  obtain ⟨TW, hTW⟩ := exists_tendsto_conj_flagStab d.nondeg FW
  obtain ⟨TV, hTV⟩ := exists_tendsto_conj_flagStab d.nondeg_QV FV
  obtain ⟨sW, LW, hW⟩ := hTW _ hp.1
  obtain ⟨sV, LV, hV⟩ := hTV _ hp.2
  set C : ℕ → ↥d.G := fun k => d.pair (TW ^ k, TV ^ k)
  set a : ℕ → ↥d.AG := fun k => ⟨d.scalarPair (sW ^ k)⁻¹ (sV ^ k)⁻¹, d.scalarPair_mem_AG _ _⟩
  have hmem : ∀ (k : ℕ) (x : ↥d.G), (a k : ↥d.G) * (C k * x * (C k)⁻¹) ∈ Ω ↔ x ∈ Ω := fun k x =>
    (hΩ.AG_mul_mem_iff _ _).trans (hΩ.conj_mem_iff _ _)
  have hlim : ∀ x ∈ d.parabolicU FW FV,
      Tendsto (fun k => (a k : ↥d.G) * (C k * (p * x) * (C k)⁻¹)) atTop (𝓝 (d.pair (LW, LV))) := by
    intro x hx
    refine ((d.continuous_pair.tendsto _).comp ((hW _ hx.1).prodMk_nhds (hV _ hx.2))).congr
      fun k => d.G_ext ?_ ?_ <;>
    simp [C, a, GGPData.scalarPair, map_inv, d.fst_pair, d.snd_pair]
  have h1 := hlim 1 (d.parabolicU FW FV).one_mem
  have hu' := hlim u hu
  rw [mul_one] at h1
  constructor
  · intro hpu
    have hL : d.pair (LW, LV) ∈ Ω :=
      hΩ.2.1.mem_of_tendsto hu' (Eventually.of_forall fun k => (hmem k _).2 hpu)
    obtain ⟨k, hk⟩ := (h1.eventually (hΩ.1.mem_nhds hL)).exists
    exact (hmem k p).1 hk
  · intro hpΩ
    have hL : d.pair (LW, LV) ∈ Ω :=
      hΩ.2.1.mem_of_tendsto h1 (Eventually.of_forall fun k => (hmem k _).2 hpΩ)
    obtain ⟨k, hk⟩ := (hu'.eventually (hΩ.1.mem_nhds hL)).exists
    exact (hmem k _).1 hk

/-! ## 2. Gluing -/

namespace LitTF

/-- `ScuspSurjOn` holds trivially for the empty set: a `θ₀` with support in `∅^{G(F)}` vanishes on
`G_reg(F)`, so `f₀ = 0`, `θ = 0` work (`isThetaF_zero`). -/
theorem scuspSurjOn_empty : ScuspSurjOn d ∅ := by
  rintro θ₀ - ⟨C₀, -, hC₀, hsupp⟩
  have h0 : ∀ g ∈ regularSet d.G d.lie, θ₀ g = 0 := fun g hg => by
    by_contra hne
    obtain ⟨x, c, hc, -⟩ := hsupp g hg hne
    exact hC₀ hc
  obtain ⟨hli, hco, -⟩ := isThetaF_zero d
  have hpair := haar_pairing_of_isThetaF d (isThetaF_zero d)
  rw [smul_zero] at hpair
  exact ⟨0, (testFunctions ↥d.G).zero_mem, fun FW FV _ p _ => by simp, by simp, 0, hli, hco,
    fun g hg => (h0 g hg).symm, hpair⟩

/-- Cutting by an invariant clopen `Ω` keeps the support compact modulo conjugation: if the
regular support of `θ₀` lies in `C₀^{G(F)}`, that of `1_Ω θ₀` lies in `(C₀ ∩ Ω)^{G(F)}`. -/
theorem indicator_support_conj {Ω C₀ : Set ↥d.G} (hΩ : IsInvariantClopen d Ω) {θ₀ : ↥d.G → ℂ}
    (hsupp : ∀ g ∈ regularSet d.G d.lie, θ₀ g ≠ 0 → ∃ x c : ↥d.G, c ∈ C₀ ∧ g = x * c * x⁻¹) :
    ∀ g ∈ regularSet d.G d.lie, Ω.indicator θ₀ g ≠ 0 →
      ∃ x c : ↥d.G, c ∈ C₀ ∩ Ω ∧ g = x * c * x⁻¹ := by
  intro g hg hne
  have hgΩ : g ∈ Ω := by
    by_contra h
    exact hne (Set.indicator_of_notMem h _)
  obtain ⟨x, c, hc, rfl⟩ := hsupp g hg (by rwa [Set.indicator_of_mem hgΩ] at hne)
  exact ⟨x, c, ⟨hc, (hΩ.conj_mem_iff x c).1 hgΩ⟩, rfl⟩

/-- **Gluing along an invariant clopen set** (the partition step of BP §5.7 / Waldspurger 2010
§6.4): if `U₁` is invariant clopen and `f ↦ θ_f` is onto `QC_c(U₁)` and onto `QC_c(U₂)`, then it
is onto `QC_c(U₁ ∪ U₂)`.  Split `θ₀ = 1_{U₁} θ₀ + 1_{U₁ᶜ} θ₀`, solve on each piece, add
(`isThetaF_add`; the kernels are integrable by `bp_integrable_kernel_scusp`). -/
theorem scuspSurjOn_union {U₁ U₂ : Set ↥d.G} (hU₁ : IsInvariantClopen d U₁)
    (h₁ : ScuspSurjOn d U₁) (h₂ : ScuspSurjOn d U₂) : ScuspSurjOn d (U₁ ∪ U₂) := by
  rintro θ₀ hq ⟨C₀, hC₀, hC₀U, hsupp⟩
  obtain ⟨f₁, hf₁, hcusp₁, hs₁, θ₁, hli₁, hco₁, heq₁, hpair₁⟩ :=
    h₁ (U₁.indicator θ₀) (fun ψ => isQuasiCharacter_indicator d ψ hU₁ (hq ψ))
      ⟨C₀ ∩ U₁, hC₀.inter_right hU₁.2.1, Set.inter_subset_right,
        indicator_support_conj d hU₁ hsupp⟩
  obtain ⟨f₂, hf₂, hcusp₂, hs₂, θ₂, hli₂, hco₂, heq₂, hpair₂⟩ :=
    h₂ (U₁ᶜ.indicator θ₀) (fun ψ => isQuasiCharacter_indicator d ψ hU₁.compl (hq ψ))
      ⟨C₀ ∩ U₁ᶜ, hC₀.inter_right hU₁.compl.2.1,
        fun c hc => (hC₀U hc.1).resolve_left hc.2, indicator_support_conj d hU₁.compl hsupp⟩
  -- pass to `measGmodAG` (`isThetaF_of_haar`), add, and come back (`haar_pairing_of_isThetaF`)
  set c : ℂ := (d.dcScaleAG.toReal : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.2 d.dcScaleAG_toReal_pos.ne'
  have hθc : IsThetaF d (f₁ + f₂) (c • θ₁ + c • θ₂) :=
    isThetaF_add d hf₁.1.continuous hf₂.1.continuous (isThetaF_of_haar d hli₁ hco₁ hpair₁)
      (isThetaF_of_haar d hli₂ hco₂ hpair₂)
      (fun f' hf' => bp_integrable_kernel_scusp d f₁ hf₁ hcusp₁ f' hf')
      (fun f' hf' => bp_integrable_kernel_scusp d f₂ hf₂ hcusp₂ f' hf')
  have hback : c⁻¹ • (c • θ₁ + c • θ₂) = θ₁ + θ₂ := by
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, one_smul]
  have hθ : LocallyIntegrable (θ₁ + θ₂) (Measure.haar : Measure ↥d.G) ∧
      ContinuousOn (θ₁ + θ₂) (regularSet d.G d.lie) ∧
      ∀ f' ∈ testFunctions ↥d.G, ∫ g, (θ₁ + θ₂) g * f' g ∂Measure.haar =
        ∫ x : d.GmodAG, orbitalInner d (f₁ + f₂) f' (Quotient.out x) ∂Measure.haar :=
    ⟨hli₁.add hli₂, hco₁.add hco₂, by rw [← hback]; exact haar_pairing_of_isThetaF d hθc⟩
  refine ⟨f₁ + f₂, add_mem hf₁ hf₂, fun FW FV hP p hp => ?_,
    (Function.support_add _ _).trans (Set.union_subset_union hs₁ hs₂), θ₁ + θ₂,
    hθ.1, hθ.2.1, fun g hg => ?_, hθ.2.2⟩
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_parabolicU_of_testFunctions d hf₁ FW FV p)
      (integrable_parabolicU_of_testFunctions d hf₂ FW FV p), hcusp₁ FW FV hP p hp,
      hcusp₂ FW FV hP p hp, add_zero]
  · simp only [Pi.add_apply]
    rw [heq₁ hg, heq₂ hg, Set.indicator_self_add_compl_apply]

end LitTF

variable (χ : CentralCharOn d)

/-- **`θ_f` vanishes off an invariant clopen set containing `supp f`** (BP §5.2, §5.5: `θ_f(x)` is,
up to sign and `D^G(x)^{1/2}`, a weighted orbital integral of `f` at `x`, which vanishes when the
conjugacy class of `x` misses `supp f`).  Route from `IsThetaF`: for a test function `f'` supported
in the open invariant set `G(F) ∖ Ω`, the orbital pairing `∫∫ f(y⁻¹ x y) f'(x)` vanishes, so
`∫ θ_f f' = 0`; hence `θ_f = 0` almost everywhere on `G(F) ∖ Ω`, and everywhere on its regular
points by local constancy of `θ_f` on `G_reg(F)`.
Status: **proved** from the formula (`thetaF`, `thetaFBP_eq_integral`): for `g ∉ Ω` every
conjugate `q⁻¹ g q` lies outside `Ω ⊇ supp f`, so the integrand vanishes; no literature input
and no `sorry`. -/
theorem thetaF_eq_zero_of_support_subset {f : ↥d.G → ℂ} (_hf : f ∈ ScuspTestFn d χ)
    {Ω : Set ↥d.G} (hΩ : IsInvariantClopen d Ω) (hs : Function.support f ⊆ Ω) :
    ∀ g ∈ regularSet d.G d.lie, g ∉ Ω → thetaF d f g = 0 := by
  intro g hg hgΩ
  have h0 : ∀ q : ↥d.G, f (q⁻¹ * g * q) = 0 := fun q => by
    by_contra hne
    exact hgΩ ((hΩ.inv_conj_mem_iff q g).1 (hs hne))
  unfold thetaF
  rw [ite_eq_left hg]
  cases d.thetaPres (d.centG g) with
  | none => rfl
  | some p =>
    change p.1.thetaFBP p.2 f g = 0
    rw [GGPData.ReducedLeviDatum.thetaFBP_eq_integral]
    unfold GGPData.weightedIntegrand
    simp [h0]

end Helpers

end GSpinGGP
