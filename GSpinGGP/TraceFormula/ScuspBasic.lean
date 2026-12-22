/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.GermTranslate
import GSpinGGP.TraceFormula.Interface
import GSpinGGP.TraceFormula.StronglyCuspidal
import GSpinGGP.GGP.Contraction

/-!
# Cutting and gluing over invariant clopen sets

General lemmas on quasi-characters and strongly cuspidal functions on `G(F)`, used for
Beuzart-Plessis, Astérisque 418, Cor 5.7.2(i) = Thesis Cor 4.8.3(i) (`TraceFormula/Scusp.lean`).

Most of them only need `Ω` open, closed and conjugation invariant; `IsInvariantClopen` asks in
addition that `Ω` be `A_G(F)`-stable.

* `isQuasiCharacter_mul_of_isLocallyConstant`: a quasi-character times a locally constant invariant
  function is a quasi-character; `isQuasiCharacter_indicator` is the case of `1_Ω`.
* `IsInvariantClopen.conj_mem_iff`, `IsInvariantClopen.AG_mul_mem_iff`, `IsInvariantClopen.compl`:
  invariant clopen sets.
* `mem_mul_parabolicU_iff`: invariant clopen sets are saturated along unipotent radicals;
  `IsStronglyCuspidalInline.indicator`: `1_Ω f` is strongly cuspidal when `f` is.
* `LitTF.scuspSurjOn_empty`, `LitTF.scuspSurjOn_union`, `LitTF.scuspSurjOn_iUnion`: gluing of
  `ScuspSurjOn` along invariant clopen sets.
* `LitTF.ScuspSurjOn.preimage_AG_mul`: translation of `ScuspSurjOn` by `A_G(F)`.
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

/-- For a conjugation-invariant set, `x g x⁻¹ ∈ Ω ↔ g ∈ Ω`. -/
theorem conj_mem_iff_of_forall_conj_mem {G : Type*} [Group G] {Ω : Set G}
    (hconj : ∀ x g : G, g ∈ Ω → x * g * x⁻¹ ∈ Ω) (x g : G) : x * g * x⁻¹ ∈ Ω ↔ g ∈ Ω :=
  ⟨fun h => by simpa [mul_assoc] using hconj x⁻¹ _ h, hconj x g⟩

/-- The indicator of a conjugation-invariant set is conjugation invariant. -/
theorem indicator_one_conj_of_forall_conj_mem {G : Type*} [Group G] {Ω : Set G}
    (hconj : ∀ x g : G, g ∈ Ω → x * g * x⁻¹ ∈ Ω) (x g : G) :
    Ω.indicator (fun _ => (1 : ℂ)) (x * g * x⁻¹) = Ω.indicator (fun _ => 1) g := by
  have hiff := conj_mem_iff_of_forall_conj_mem hconj x g
  by_cases hg : g ∈ Ω
  · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hiff.2 hg)]
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (mt hiff.1 hg)]

theorem IsInvariantClopen.conj_mem_iff {Ω : Set ↥d.G} (hΩ : IsInvariantClopen d Ω) (x g : ↥d.G) :
    x * g * x⁻¹ ∈ Ω ↔ g ∈ Ω :=
  conj_mem_iff_of_forall_conj_mem hΩ.2.2.1 x g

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
is and `Ω` is open, closed and conjugation invariant (`1_Ω` is locally constant and invariant,
`isQuasiCharacter_mul_of_isLocallyConstant`). -/
theorem isQuasiCharacter_indicator (ψ : NontrivialAddChar F) {Ω : Set ↥d.G}
    (hΩ : IsClopen Ω) (hconj : ∀ x g : ↥d.G, g ∈ Ω → x * g * x⁻¹ ∈ Ω) {θ : ↥d.G → ℂ}
    (hθ : IsQuasiCharacter d.G d.lie d.bilin ψ θ) :
    IsQuasiCharacter d.G d.lie d.bilin ψ (Ω.indicator θ) := by
  have he : Ω.indicator θ = fun g => Ω.indicator (fun _ => (1 : ℂ)) g * θ g := by
    funext g
    by_cases hg : g ∈ Ω
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg, one_mul]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_mul]
  rw [he]
  refine isQuasiCharacter_mul_of_isLocallyConstant d ψ
    (isLocallyConstant_indicator_of_isClopen hΩ (IsLocallyConstant.const 1))
    (indicator_one_conj_of_forall_conj_mem hconj) hθ

variable (d)

/-- **Invariant clopen sets are saturated along unipotent radicals** (only invariance and `Ω` open
and closed are used, not complete invariance as in BP §3.1).  For `p ∈ P(F)`, some `c ∈ G(F)` has
`c^k (p u) c^{-k} → L` for all `u ∈ U(F)`, with `L` independent of `u`
(`GGPData.exists_tendsto_conj_whittB`); so `p u ∈ Ω ↔ L ∈ Ω ↔ p ∈ Ω`
(`mem_iff_of_tendsto_of_isClopen`). -/
theorem mem_mul_parabolicU_iff {Ω : Set ↥d.G} (hΩ : IsClopen Ω)
    (hconj : ∀ x g : ↥d.G, g ∈ Ω → x * g * x⁻¹ ∈ Ω)
    (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) {p : ↥d.G}
    (hp : p ∈ d.parabolicP FW FV) {u : ↥d.G} (hu : u ∈ d.parabolicU FW FV) :
    p * u ∈ Ω ↔ p ∈ Ω := by
  obtain ⟨c, hc⟩ := d.exists_tendsto_conj_whittB FW FV
  obtain ⟨L, hL⟩ := hc p hp
  exact mem_iff_of_tendsto_of_isClopen hΩ.isOpen hΩ.isClosed
    (φ := fun k x => c ^ k * x * (c ^ k)⁻¹)
    (fun k x => conj_mem_iff_of_forall_conj_mem hconj _ x) (hL u hu)
    (by simpa using hL 1 (one_mem _))

/-- `(1_Ω f)(p u) = 1_Ω(p) f(p u)` for `p ∈ P(F)`, `u ∈ U(F)` (`mem_mul_parabolicU_iff`). -/
theorem indicator_mul_parabolicU {Ω : Set ↥d.G} (hΩ : IsClopen Ω)
    (hconj : ∀ x g : ↥d.G, g ∈ Ω → x * g * x⁻¹ ∈ Ω)
    (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) {p : ↥d.G}
    (hp : p ∈ d.parabolicP FW FV) (f : ↥d.G → ℂ) {u : ↥d.G} (hu : u ∈ d.parabolicU FW FV) :
    Ω.indicator f (p * u) = Ω.indicator (fun _ => (1 : ℂ)) p * f (p * u) := by
  have hiff := mem_mul_parabolicU_iff d hΩ hconj FW FV hp hu
  by_cases hpΩ : p ∈ Ω
  · rw [Set.indicator_of_mem (hiff.2 hpΩ), Set.indicator_of_mem hpΩ, one_mul]
  · rw [Set.indicator_of_notMem (mt hiff.1 hpΩ), Set.indicator_of_notMem hpΩ, zero_mul]

/-- `1_Ω f ∈ C_c^∞(G(F))` for `f ∈ C_c^∞(G(F))` and `Ω` open and closed. -/
theorem indicator_mem_testFunctions_of_isClopen {Ω : Set ↥d.G} (hΩ : IsClopen Ω)
    {f : ↥d.G → ℂ} (hf : f ∈ testFunctions ↥d.G) : Ω.indicator f ∈ testFunctions ↥d.G :=
  ⟨isLocallyConstant_indicator_of_isClopen hΩ hf.1,
    hf.2.mono (Set.support_indicator.trans_subset Set.inter_subset_right)⟩

variable {d} in
/-- **`1_Ω f` is strongly cuspidal** when `f` is and `Ω` is open, closed and conjugation invariant
(Waldspurger 2010, §5.1, p. 1195). -/
theorem IsStronglyCuspidalInline.indicator {f : ↥d.G → ℂ} (hf : IsStronglyCuspidalInline d f)
    {Ω : Set ↥d.G} (hΩ : IsClopen Ω) (hconj : ∀ x g : ↥d.G, g ∈ Ω → x * g * x⁻¹ ∈ Ω) :
    IsStronglyCuspidalInline d (Ω.indicator f) := fun FW FV hP p hp => by
  refine (integral_congr_ae (Eventually.of_forall fun u =>
    indicator_mul_parabolicU d hΩ hconj FW FV hp f u.2)).trans ?_
  rw [integral_const_mul, hf FW FV hP p hp, mul_zero]

variable {d} in
/-- The sum of two strongly cuspidal functions in `C_c^∞(G(F))` is strongly cuspidal. -/
theorem IsStronglyCuspidalInline.add {f₁ f₂ : ↥d.G → ℂ} (hf₁ : f₁ ∈ testFunctions ↥d.G)
    (hf₂ : f₂ ∈ testFunctions ↥d.G) (h₁ : IsStronglyCuspidalInline d f₁)
    (h₂ : IsStronglyCuspidalInline d f₂) : IsStronglyCuspidalInline d (f₁ + f₂) :=
  fun FW FV hP p hp => by
    simp only [Pi.add_apply]
    rw [integral_add (integrable_parabolicU_of_testFunctions d hf₁ FW FV p)
      (integrable_parabolicU_of_testFunctions d hf₂ FW FV p), h₁ FW FV hP p hp,
      h₂ FW FV hP p hp, add_zero]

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

/-- Cutting by a conjugation-invariant `Ω` keeps the support compact modulo conjugation: if the
regular support of `θ₀` lies in `C₀^{G(F)}`, that of `1_Ω θ₀` lies in `(C₀ ∩ Ω)^{G(F)}`. -/
theorem indicator_support_conj {Ω C₀ : Set ↥d.G}
    (hconj : ∀ x g : ↥d.G, g ∈ Ω → x * g * x⁻¹ ∈ Ω) {θ₀ : ↥d.G → ℂ}
    (hsupp : ∀ g ∈ regularSet d.G d.lie, θ₀ g ≠ 0 → ∃ x c : ↥d.G, c ∈ C₀ ∧ g = x * c * x⁻¹) :
    ∀ g ∈ regularSet d.G d.lie, Ω.indicator θ₀ g ≠ 0 →
      ∃ x c : ↥d.G, c ∈ C₀ ∩ Ω ∧ g = x * c * x⁻¹ := by
  intro g hg hne
  have hgΩ : g ∈ Ω := by
    by_contra h
    exact hne (Set.indicator_of_notMem h _)
  obtain ⟨x, c, hc, rfl⟩ := hsupp g hg (by rwa [Set.indicator_of_mem hgΩ] at hne)
  exact ⟨x, c, ⟨hc, (conj_mem_iff_of_forall_conj_mem hconj x c).1 hgΩ⟩, rfl⟩

/-- If `θ₁` and `θ₂` represent the orbital pairings of strongly cuspidal `f₁, f₂ ∈ C_c^∞(G(F))` for
`Measure.haar` on `G(F)/A_G(F)`, then `θ₁ + θ₂` represents that of `f₁ + f₂` (`isThetaF_add`; the
kernels are integrable by `bp_integrable_kernel_scusp`). -/
private theorem haar_pairing_add {f₁ f₂ θ₁ θ₂ : ↥d.G → ℂ} (hf₁ : f₁ ∈ testFunctions ↥d.G)
    (hf₂ : f₂ ∈ testFunctions ↥d.G) (hcusp₁ : IsStronglyCuspidalInline d f₁)
    (hcusp₂ : IsStronglyCuspidalInline d f₂)
    (hli₁ : LocallyIntegrable θ₁ (Measure.haar : Measure ↥d.G))
    (hli₂ : LocallyIntegrable θ₂ (Measure.haar : Measure ↥d.G))
    (hco₁ : ContinuousOn θ₁ (regularSet d.G d.lie)) (hco₂ : ContinuousOn θ₂ (regularSet d.G d.lie))
    (hpair₁ : ∀ f' ∈ testFunctions ↥d.G, ∫ g, θ₁ g * f' g ∂Measure.haar =
      ∫ x : d.GmodAG, orbitalInner d f₁ f' (Quotient.out x) ∂Measure.haar)
    (hpair₂ : ∀ f' ∈ testFunctions ↥d.G, ∫ g, θ₂ g * f' g ∂Measure.haar =
      ∫ x : d.GmodAG, orbitalInner d f₂ f' (Quotient.out x) ∂Measure.haar) :
    ∀ f' ∈ testFunctions ↥d.G, ∫ g, (θ₁ + θ₂) g * f' g ∂Measure.haar =
      ∫ x : d.GmodAG, orbitalInner d (f₁ + f₂) f' (Quotient.out x) ∂Measure.haar := by
  -- pass to `measGmodAG` (`isThetaF_of_haar`), add, and come back (`haar_pairing_of_isThetaF`)
  have h := haar_pairing_of_isThetaF d (isThetaF_add d hf₁.1.continuous hf₂.1.continuous
    (isThetaF_of_haar d hli₁ hco₁ hpair₁) (isThetaF_of_haar d hli₂ hco₂ hpair₂)
    (fun f' hf' => bp_integrable_kernel_scusp d f₁ hf₁ hcusp₁ f' hf')
    (fun f' hf' => bp_integrable_kernel_scusp d f₂ hf₂ hcusp₂ f' hf'))
  rwa [← smul_add, inv_smul_smul₀ (Complex.ofReal_ne_zero.2 d.dcScaleAG_toReal_pos.ne')] at h

/-- **Gluing along an invariant clopen set** (the partition step of BP §5.7 / Waldspurger 2010
§6.4): if `U₁` is open, closed and conjugation invariant, and `f ↦ θ_f` is onto `QC_c(U₁)` and onto
`QC_c(U₂)`, then it is onto `QC_c(U₁ ∪ U₂)`.  Split `θ₀ = 1_{U₁} θ₀ + 1_{U₁ᶜ} θ₀`, solve on each
piece, add (`haar_pairing_add`). -/
theorem scuspSurjOn_union {U₁ U₂ : Set ↥d.G} (hU₁ : IsClopen U₁)
    (hconj : ∀ x g : ↥d.G, g ∈ U₁ → x * g * x⁻¹ ∈ U₁) (h₁ : ScuspSurjOn d U₁)
    (h₂ : ScuspSurjOn d U₂) : ScuspSurjOn d (U₁ ∪ U₂) := by
  rintro θ₀ hq ⟨C₀, hC₀, hC₀U, hsupp⟩
  have hconj' : ∀ x g : ↥d.G, g ∈ U₁ᶜ → x * g * x⁻¹ ∈ U₁ᶜ := fun x g hg h =>
    hg ((conj_mem_iff_of_forall_conj_mem hconj x g).1 h)
  obtain ⟨f₁, hf₁, hcusp₁, hs₁, θ₁, hli₁, hco₁, heq₁, hpair₁⟩ :=
    h₁ (U₁.indicator θ₀) (fun ψ => isQuasiCharacter_indicator d ψ hU₁ hconj (hq ψ))
      ⟨C₀ ∩ U₁, hC₀.inter_right hU₁.isClosed, Set.inter_subset_right,
        indicator_support_conj d hconj hsupp⟩
  obtain ⟨f₂, hf₂, hcusp₂, hs₂, θ₂, hli₂, hco₂, heq₂, hpair₂⟩ :=
    h₂ (U₁ᶜ.indicator θ₀) (fun ψ => isQuasiCharacter_indicator d ψ hU₁.compl hconj' (hq ψ))
      ⟨C₀ ∩ U₁ᶜ, hC₀.inter_right hU₁.compl.isClosed,
        fun c hc => (hC₀U hc.1).resolve_left hc.2, indicator_support_conj d hconj' hsupp⟩
  have hcusp₁' : IsStronglyCuspidalInline d f₁ := hcusp₁
  have hcusp₂' : IsStronglyCuspidalInline d f₂ := hcusp₂
  refine ⟨f₁ + f₂, add_mem hf₁ hf₂, hcusp₁'.add hf₁ hf₂ hcusp₂',
    (Function.support_add _ _).trans (Set.union_subset_union hs₁ hs₂), θ₁ + θ₂, hli₁.add hli₂,
    hco₁.add hco₂, fun g hg => ?_,
    haar_pairing_add d hf₁ hf₂ hcusp₁' hcusp₂' hli₁ hli₂ hco₁ hco₂ hpair₁ hpair₂⟩
  simp only [Pi.add_apply]
  rw [heq₁ hg, heq₂ hg, Set.indicator_self_add_compl_apply]

/-- **Gluing over a family** `U_i` of open, closed and conjugation-invariant sets: a compact
`C₀ ⊆ ⋃ U_i` lies in a finite union, which is treated by `scuspSurjOn_union`. -/
theorem scuspSurjOn_iUnion {ι : Type*} {U : ι → Set ↥d.G} (hU : ∀ i, IsClopen (U i))
    (hconj : ∀ i, ∀ x g : ↥d.G, g ∈ U i → x * g * x⁻¹ ∈ U i) (h : ∀ i, ScuspSurjOn d (U i)) :
    ScuspSurjOn d (⋃ i, U i) := by
  classical
  have hfin : ∀ s : Finset ι, ScuspSurjOn d (⋃ i ∈ s, U i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using scuspSurjOn_empty d
    | insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact scuspSurjOn_union d (hU i) (hconj i) (h i) ih
  rintro θ₀ hq ⟨C₀, hC₀, hC₀U, hsupp⟩
  obtain ⟨s, hs⟩ := hC₀.elim_finite_subcover U (fun i => (hU i).isOpen) hC₀U
  obtain ⟨f₀, hf₀, hcusp, hsub, hθ⟩ := hfin s θ₀ hq ⟨C₀, hC₀, hs, hsupp⟩
  exact ⟨f₀, hf₀, hcusp, hsub.trans (Set.iUnion₂_subset fun i _ => Set.subset_iUnion U i), hθ⟩

variable {d} in
/-- **Translation by `a ∈ A_G(F)`**: if `f ↦ θ_f` is onto `QC_c(Ω)`, it is onto `QC_c(a⁻¹ Ω)`.
For `θ₀ ∈ QC_c(a⁻¹ Ω)`, `θ₀(a⁻¹ ·)` is in `QC_c(Ω)` (`isQuasiCharacter_comp_mul_AG`); if it is
`θ_f`, then `θ₀ = θ_{f(a ·)}`, since `a` is central and lies in every parabolic subgroup. -/
theorem ScuspSurjOn.preimage_AG_mul {Ω : Set ↥d.G} (h : ScuspSurjOn d Ω) (a : ↥d.AG) :
    ScuspSurjOn d ((fun g => (a : ↥d.G) * g) ⁻¹' Ω) := by
  have ha : ∀ g : ↥d.G, (a : ↥d.G) * g = g * a := fun g =>
    (Subgroup.mem_center_iff.mp (d.AG_le_center a.2) g).symm
  have ha' : ∀ g : ↥d.G, ((a⁻¹ : ↥d.AG) : ↥d.G) * g = g * ((a⁻¹ : ↥d.AG) : ↥d.G) := fun g =>
    (Subgroup.mem_center_iff.mp (d.AG_le_center (a⁻¹).2) g).symm
  rintro θ₀ hq ⟨C₀, hC₀, hC₀Ω, hsupp⟩
  obtain ⟨f, hf, hcusp, hsub, θ, hli, hco, heq, hpair⟩ :=
    h (fun g => θ₀ (((a⁻¹ : ↥d.AG) : ↥d.G) * g))
      (fun ψ => isQuasiCharacter_comp_mul_AG ψ a⁻¹ (hq ψ))
      ⟨(fun g => (a : ↥d.G) * g) '' C₀, hC₀.image (continuous_const.mul continuous_id),
        Set.image_subset_iff.2 hC₀Ω, fun g hg hne => by
          obtain ⟨x, c, hc, hxc⟩ := hsupp _ (mul_mem_regularSet_of_mem_AG d a⁻¹ hg) hne
          refine ⟨x, a * c, ⟨c, hc, rfl⟩, ?_⟩
          have e := conj_mul_of_commute ha x⁻¹ c
          rw [inv_inv] at e
          rw [e, ← hxc, InvMemClass.coe_inv, mul_inv_cancel_left]⟩
  refine ⟨fun g => f (a * g), testFunctions_mul_left d hf a, fun FW FV hP p hp => ?_,
    fun g hg => hsub hg, fun g => θ (a * g), locallyIntegrable_comp_mul_left d hli a,
    hco.comp (continuous_const.mul continuous_id).continuousOn
      fun g hg => mul_mem_regularSet_of_mem_AG d a hg, fun g hg => ?_, fun f' hf' => ?_⟩
  · simpa only [mul_assoc] using
      hcusp FW FV hP (a * p) (mul_mem (d.AG_le_whittB FW FV a.2) hp)
  · simpa using heq (mul_mem_regularSet_of_mem_AG d a hg)
  · -- substitute `g ↦ a⁻¹ g` on both sides
    have e := hpair _ (testFunctions_mul_left d hf' (a : ↥d.G)⁻¹)
    rw [← integral_mul_left_eq_self _ (a : ↥d.G)] at e
    simp only [inv_mul_cancel_left] at e
    refine e.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    exact orbitalInner_comp_mul_AG d f a f' _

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
