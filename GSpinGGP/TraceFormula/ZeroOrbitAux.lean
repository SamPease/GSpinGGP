/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.SelfDual
import GSpinGGP.Foundations.VanDantzig
import GSpinGGP.Foundations.JordanSum
import GSpinGGP.TraceFormula.JHatSelfDual

/-!
# The zero nilpotent orbit and measures on a point

Generic helpers (namespace `HypVAux`) for Lie algebras in which every element is regular
semisimple: self-dual measures on the zero space, the orbit measure and `ĵ` of the zero orbit
(`ĵ(0, ·) = 1`, `jHat_zeroOrbit_eq_one`), Haar measures on a point, local constancy along
`x e^X`, and the even Clifford algebra of a line or a plane (`even_comm_of_finrank_two`).  They are used for the triples with a hyperbolic-plane factor
(`TraceFormula/Lie.lean`, `TraceFormula/HypPlaneSoW.lean`).

In namespace `GSpinGGP`: `ĵ(0, X) = 1` at regular semisimple `X` when the form is nondegenerate on
`𝔤` and `𝔤_reg` is open (`jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen`), and on an abelian `𝔤`
the zero orbit is regular (`zeroOrbit_mem_nilReg_of_isLieAbelian`).
-/

noncomputable section

open MeasureTheory Topology Filter

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace HypVAux

set_option linter.style.haveILetI false

open Module CliffordAlgebra Polynomial
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section SelfDualZero

variable {V : Type*} [AddCommGroup V] [Module F V] [TopologicalSpace V] [MeasurableSpace V]

/-- `ψ(0) = 1`. -/
@[simp] lemma nontrivialAddChar_zero (ψ : NontrivialAddChar F) : ψ 0 = 1 := by
  show ((ψ.toAddChar 0 : Circle) : ℂ) = 1
  simp

/-- On a subsingleton every set is `∅` or `univ`, hence measurable. -/
lemma measurableSet_of_subsingleton [Subsingleton V] (s : Set V) : MeasurableSet s := by
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]; exact MeasurableSet.empty
  · have : s = Set.univ := Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
    rw [this]; exact MeasurableSet.univ

lemma measurableSingletonClass_of_subsingleton [Subsingleton V] : MeasurableSingletonClass V :=
  ⟨fun _ => measurableSet_of_subsingleton _⟩

/-- `dirac 0` is a Haar measure on a zero-dimensional space. -/
lemma isAddHaarMeasure_dirac_zero [Subsingleton V] : (Measure.dirac (0 : V)).IsAddHaarMeasure where
  lt_top_of_isCompact _ _ := measure_lt_top _ _
  map_add_left_eq_self a := by
    rw [Measure.map_dirac' (fun s _ => measurableSet_of_subsingleton _), add_zero]
    rw [Subsingleton.elim a 0]
  open_pos U _ hU := by
    obtain ⟨x, hx⟩ := hU
    rw [Measure.dirac_apply' _ (measurableSet_of_subsingleton U),
      Set.indicator_of_mem (Subsingleton.elim x (0 : V) ▸ hx)]
    simp

/-- **Non-vacuity of `IsSelfDual`**: on a zero-dimensional space `dirac 0` is self-dual for every
form `B` and character `ψ`. -/
theorem isSelfDual_dirac_zero [Subsingleton V] (B : LinearMap.BilinForm F V)
    (ψ : NontrivialAddChar F) : IsSelfDual (Measure.dirac (0 : V)) B ψ := by
  haveI := measurableSingletonClass_of_subsingleton (V := V)
  refine ⟨isAddHaarMeasure_dirac_zero, fun f _ Z => ?_⟩
  simp only [fourierWRT, integral_dirac, map_zero, LinearMap.zero_apply, neg_zero,
    nontrivialAddChar_zero, mul_one]
  rw [Subsingleton.elim Z 0]

/-- The self-dual measure on a zero-dimensional space is unique: it is `dirac 0`
(apply Fourier inversion to `f ≡ 1`: `μ(pt)² = 1`). -/
theorem eq_dirac_of_isSelfDual [Subsingleton V] {μ : Measure V} {B : LinearMap.BilinForm F V}
    {ψ : NontrivialAddChar F} (h : IsSelfDual μ B ψ) : μ = Measure.dirac 0 := by
  letI : Unique V := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  have htest : IsTestFn (fun _ : V => (1 : ℂ)) :=
    ⟨IsLocallyConstant.const _, IsCompact.of_isClosed_subset
      (Set.finite_univ.isCompact) (isClosed_tsupport _) (Set.subset_univ _)⟩
  have h1 := h.2 _ htest 0
  have hd : (default : V) = 0 := Subsingleton.elim _ _
  simp only [fourierWRT, integral_unique, hd, map_zero, LinearMap.zero_apply, neg_zero,
    nontrivialAddChar_zero, mul_one] at h1
  -- `h1 : μ.real univ * μ.real univ = 1`
  have hc : μ.real Set.univ = 1 := by
    have h0 : 0 ≤ μ.real Set.univ := measureReal_nonneg
    have h1' : (μ.real Set.univ : ℂ) * (μ.real Set.univ : ℂ) = 1 := by
      simpa using h1
    have h2 : μ.real Set.univ * μ.real Set.univ = 1 := by exact_mod_cast h1'
    nlinarith
  have hU : μ Set.univ = 1 := by
    rw [measureReal_def] at hc
    have hne : μ Set.univ ≠ ⊤ := by
      intro htop; rw [htop] at hc; simp at hc
    rw [← ENNReal.ofReal_toReal hne, hc, ENNReal.ofReal_one]
  ext s hs
  rcases s.eq_empty_or_nonempty with h' | ⟨x, hx⟩
  · simp [h']
  · have : s = Set.univ := Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
    subst this
    simp [hU]

/-- `selfDualMeasure B ψ = dirac 0` on a zero-dimensional space. -/
theorem selfDualMeasure_eq_dirac_zero [Subsingleton V] (B : LinearMap.BilinForm F V)
    (ψ : NontrivialAddChar F) : selfDualMeasure B ψ = Measure.dirac 0 := by
  have h : ∃ μ, IsSelfDual μ B ψ := ⟨_, isSelfDual_dirac_zero B ψ⟩
  unfold selfDualMeasure
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact eq_dirac_of_isSelfDual h.choose_spec

theorem selfDualMeasure_ne_zero [IsTopologicalAddGroup V] {B : LinearMap.BilinForm F V}
    {ψ : NontrivialAddChar F} (h : ∃ μ, IsSelfDual μ B ψ) : selfDualMeasure B ψ ≠ 0 := by
  haveI := selfDualMeasure_isAddHaar h
  intro h0
  have := isOpen_univ.measure_ne_zero (selfDualMeasure B ψ) ⟨(0 : V), Set.mem_univ _⟩
  rw [h0] at this
  simp at this

/-- `selfDualMeasure B ψ` is always locally finite (it is Haar or `0`). -/
theorem isLocallyFiniteMeasure_selfDualMeasure [WeaklyLocallyCompactSpace V]
    (B : LinearMap.BilinForm F V) (ψ : NontrivialAddChar F) :
    IsLocallyFiniteMeasure (selfDualMeasure B ψ) := by
  unfold selfDualMeasure
  split_ifs with h
  · haveI := h.choose_spec.1
    infer_instance
  · infer_instance

end SelfDualZero

section ZeroOrbit

variable {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A]
  [IsModuleTopology F A]

/-- The zero nilpotent orbit `{0} ∈ Nil(𝔤)`. -/
def zeroOrbit (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) : NilOrbit G 𝔤 :=
  Quotient.mk (nilSetoid G 𝔤) ⟨0, 𝔤.zero_mem, IsNilpotent.zero⟩

lemma mem_nilOrbitSet_zeroOrbit {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} (X : ↥𝔤) :
    X ∈ nilOrbitSet (zeroOrbit G 𝔤) ↔ X = 0 := by
  constructor
  · rintro ⟨_, hX⟩
    obtain ⟨g, _, hg⟩ := Quotient.exact hX
    apply Subtype.ext
    have : (X : A) = (↑g⁻¹ : A) * ((g : A) * (X : A) * (↑g⁻¹ : A)) * (g : A) := by
      simp [mul_assoc]
    rw [this]
    simp only at hg
    rw [hg]; simp
  · rintro rfl
    exact ⟨IsNilpotent.zero, rfl⟩

lemma nilOrbitSet_zeroOrbit {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} :
    nilOrbitSet (zeroOrbit G 𝔤) = {0} := by
  ext X; simp [mem_nilOrbitSet_zeroOrbit]

lemma subsingleton_of_isCompl_top {𝔤 : LieSubalgebra F A} {C : Submodule F ↥𝔤}
    (hC : IsCompl C ⊤) : Subsingleton ↥C := by
  have hC' : C = ⊥ := by
    have := hC.inf_eq_bot
    rwa [inf_top_eq] at this
  subst hC'
  infer_instance

/-- **Non-vacuity of `IsOrbitMeasure`**: for every `(G, 𝔤, b, ψ)`, `dirac 0` is the orbit measure
of the zero orbit (Thesis §2.4: `μ_0 = δ_0`). -/
theorem isOrbitMeasure_zeroOrbit (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A)
    (b : LinearMap.BilinForm F A) (ψ : NontrivialAddChar F) :
    IsOrbitMeasure G 𝔤 b ψ (zeroOrbit G 𝔤) (Measure.dirac 0) := by
  haveI := measurableSingletonClass_lie 𝔤
  refine ⟨?_, ?_, ?_⟩
  · rw [nilOrbitSet_zeroOrbit, Measure.dirac_apply]
    simp
  · intro g _ S _
    rw [Measure.dirac_apply, Measure.dirac_apply]
    have : ((0 : ↥𝔤) ∈ Subtype.val ⁻¹' (conjAd F g ⁻¹' (Subtype.val '' S))) ↔ (0 : ↥𝔤) ∈ S := by
      simp only [Set.mem_preimage, ZeroMemClass.coe_zero, conjAd_apply, mul_zero, zero_mul,
        Set.mem_image]
      constructor
      · rintro ⟨x, hx, hx0⟩
        rwa [show x = 0 from Subtype.ext hx0] at hx
      · intro h; exact ⟨0, h, rfl⟩
    by_cases h : (0 : ↥𝔤) ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt this.mp h)]
  · intro X hX C hC
    rw [mem_nilOrbitSet_zeroOrbit] at hX
    subst hX
    have hker : LinearMap.ker (LieAlgebra.ad F ↥𝔤 (0 : ↥𝔤)) = ⊤ := by
      rw [map_zero]; exact LinearMap.ker_zero
    rw [hker] at hC
    haveI := subsingleton_of_isCompl_top hC
    refine ⟨Set.univ, univ_mem, fun S _ _ => ?_⟩
    rw [selfDualMeasure_eq_dirac_zero, Measure.dirac_apply' _ (measurableSet_of_subsingleton S),
      Measure.dirac_apply]
    rcases S.eq_empty_or_nonempty with hS | ⟨y, hy⟩
    · subst hS; simp
    · have h0 : (0 : ↥C) ∈ S := Subsingleton.elim y 0 ▸ hy
      have hm : (0 : ↥𝔤) ∈ Subtype.val ⁻¹'
          ((fun Y : ↥C ↦ orbitMap F ((0 : ↥𝔤) : A) ((Y : ↥𝔤) : A)) '' S) :=
        ⟨0, h0, by simp [orbitMap]⟩
      rw [Set.indicator_of_mem h0, Set.indicator_of_mem hm]
      rfl

/-- The zero orbit has a *unique* orbit measure, `dirac 0`. -/
theorem eq_dirac_of_isOrbitMeasure_zeroOrbit {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {μ : Measure ↥𝔤}
    (h : IsOrbitMeasure G 𝔤 b ψ (zeroOrbit G 𝔤) μ) : μ = Measure.dirac 0 := by
  haveI := measurableSingletonClass_lie 𝔤
  obtain ⟨h1, -, h3⟩ := h
  rw [nilOrbitSet_zeroOrbit] at h1
  have hC : IsCompl (⊥ : Submodule F ↥𝔤) (LinearMap.ker (LieAlgebra.ad F ↥𝔤 (0 : ↥𝔤))) := by
    rw [map_zero, LinearMap.ker_zero]; exact isCompl_bot_top
  obtain ⟨U, hU, hS⟩ := h3 0 ((mem_nilOrbitSet_zeroOrbit 0).mpr rfl) ⊥ hC
  have hsub : ∀ Y ∈ (Set.univ : Set ↥(⊥ : Submodule F ↥𝔤)), ((Y : ↥𝔤) : A) ∈ U := by
    intro Y _
    rw [show Y = 0 from Subsingleton.elim _ _]
    exact mem_of_mem_nhds hU
  have h0 := hS Set.univ MeasurableSet.univ hsub
  rw [selfDualMeasure_eq_dirac_zero, measure_univ] at h0
  have himg : (Subtype.val ⁻¹' ((fun Y : ↥(⊥ : Submodule F ↥𝔤) ↦
      orbitMap F ((0 : ↥𝔤) : A) ((Y : ↥𝔤) : A)) '' Set.univ) : Set ↥𝔤) = {0} := by
    ext Z
    simp only [Set.mem_preimage, Set.image_univ, Set.mem_range, Set.mem_singleton_iff,
      orbitMap, ZeroMemClass.coe_zero, mul_zero, zero_mul]
    constructor
    · rintro ⟨_, hZ⟩; exact Subtype.ext hZ.symm
    · rintro rfl; exact ⟨0, rfl⟩
  rw [himg] at h0
  have hae : ∀ᵐ x ∂μ, x ∈ ({0} : Set ↥𝔤) := by
    rw [ae_iff]; exact h1
  rw [← Measure.restrict_eq_self_of_ae_mem hae, Measure.restrict_singleton, h0, one_smul]

/-- `orbitMeasure G 𝔤 b ψ (zeroOrbit) = dirac 0`: the epsilon is not junk. -/
theorem orbitMeasure_zeroOrbit (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A)
    (b : LinearMap.BilinForm F A) (ψ : NontrivialAddChar F) :
    orbitMeasure G 𝔤 b ψ (zeroOrbit G 𝔤) = Measure.dirac 0 := by
  have h : ∃ μ, IsOrbitMeasure G 𝔤 b ψ (zeroOrbit G 𝔤) μ := ⟨_, isOrbitMeasure_zeroOrbit G 𝔤 b ψ⟩
  unfold orbitMeasure
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact eq_dirac_of_isOrbitMeasure_zeroOrbit h.choose_spec

/-- **Non-vacuity of `IsJHat`**: `ĵ(0, ·) = 1` (`μ_0(f̂) = f̂(0) = ∫_𝔤 f`). -/
theorem isJHat_zeroOrbit_one (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A)
    (b : LinearMap.BilinForm F A) (ψ : NontrivialAddChar F) :
    IsJHat G 𝔤 b ψ (zeroOrbit G 𝔤) (fun _ => 1) := by
  haveI := measurableSingletonClass_lie 𝔤
  haveI := locallyCompactSpace_lie 𝔤
  haveI : IsLocallyFiniteMeasure (selfDualHaar 𝔤 b ψ) :=
    isLocallyFiniteMeasure_selfDualMeasure (restrictForm 𝔤 b) ψ
  refine ⟨continuousOn_const, locallyIntegrable_const 1, fun f _ => ?_⟩
  rw [orbitMeasure_zeroOrbit, integral_dirac]
  simp [fourierLie, fourierWRT, selfDualHaar]

theorem exists_isJHat_zeroOrbit (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A)
    (b : LinearMap.BilinForm F A) (ψ : NontrivialAddChar F) :
    ∃ j, IsJHat G 𝔤 b ψ (zeroOrbit G 𝔤) j :=
  ⟨_, isJHat_zeroOrbit_one G 𝔤 b ψ⟩


end ZeroOrbit

section Generic


/-- On a one-point group the Haar measure of Mathlib (`haarMeasure K₀` with `K₀(K₀) = 1`) is the
unit point mass: `haar(univ) = 1`. -/
theorem haar_univ_of_subsingleton {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Subsingleton X] : (Measure.haar : Measure X) Set.univ = 1 := by
  set K₀ : TopologicalSpace.PositiveCompacts X := Classical.arbitrary _
  have hK : (K₀ : Set X) = Set.univ := K₀.nonempty.eq_univ
  change Measure.haarMeasure K₀ Set.univ = 1
  rw [← hK]
  exact Measure.haarMeasure_self

theorem haar_real_univ_of_subsingleton {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Subsingleton X] : (Measure.haar : Measure X).real Set.univ = 1 := by
  rw [measureReal_def, haar_univ_of_subsingleton, ENNReal.toReal_one]

/-- On a subsingleton, an integral is the value times the total mass. -/
theorem integral_of_subsingleton {X E : Type*} [MeasurableSpace X] [Subsingleton X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure X) (φ : X → E) (x₀ : X) :
    ∫ x, φ x ∂μ = μ.real Set.univ • φ x₀ := by
  have : φ = fun _ => φ x₀ := funext fun x => congrArg φ (Subsingleton.elim x x₀)
  rw [this, integral_const]


variable {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A]
  [IsModuleTopology F A]


theorem expA_zero : expA F (0 : A) = 1 := by
  letI := isTopologicalRing_of_moduleTopology F A
  exact NormedSpace.exp_zero

/-- The exponential is continuous at `0`. -/
theorem continuousAt_expA_zero : ContinuousAt (expA F : A → A) 0 := by
  letI := isTopologicalRing_of_moduleTopology F A
  obtain ⟨U, hU, -, h⟩ := expA_aux F (A := A)
  set B := Metric.eball (0 : (Fin (Module.finrank F A) → F) →L[F] (Fin (Module.finrank F A) → F))
    (NormedSpace.expSeries F ((Fin (Module.finrank F A) → F) →L[F]
      (Fin (Module.finrank F A) → F))).radius
  have heq : (fun X : A => lmulPiInv F (NormedSpace.exp (lmulPi F X))) =ᶠ[𝓝 0] expA F := by
    filter_upwards [hU] with X hX
    rw [← (h X hX).2.2, lmulPiInv_lmulPi]
  refine ContinuousAt.congr ?_ heq
  have h0 : lmulPi F (0 : A) ∈ B := (h 0 (mem_of_mem_nhds hU)).1
  have hexp : ContinuousAt (NormedSpace.exp : _ → _) (lmulPi F (0 : A)) :=
    (NormedSpace.continuousOn_exp (𝕂 := F)).continuousAt (Metric.isOpen_eball.mem_nhds h0)
  exact (lmulPiInv F).continuous.continuousAt.comp
    (hexp.comp (continuous_lmulPi F).continuousAt)

/-- **Local constancy transported along `x e^X`**: if `θ` is constant near `x` in `G(F)`, then
`θ(y) = θ(x)` whenever `y = x e^X` with `X` in a neighbourhood of `0` (the topology of
`G(F) ⊆ Aˣ` is that of `A × Aᵐᵒᵖ` via `(y, y⁻¹)`; `e^{-X} x⁻¹` is the inverse of `x e^X`). -/
theorem exists_nhds_zero_mul_expA {G : Subgroup Aˣ} {θ : ↥G → ℂ} {x : ↥G}
    (hθ : ∀ᶠ y in 𝓝 x, θ y = θ x) :
    ∃ ω ∈ 𝓝 (0 : A), ∀ X ∈ ω, ∀ y : ↥G,
      ((y : Aˣ) : A) = ((x : Aˣ) : A) * expA F X → θ y = θ x := by
  obtain ⟨U, hU, hUθ⟩ := hθ.exists_mem
  exact ⟨_, eventually_mul_expA_mem F hU, fun X hX y hy => hUθ y (hX y hy)⟩


/-- **`ĵ(0, ·) = 1` pointwise** on a Lie algebra all of whose elements are regular semisimple
(e.g. an abelian `𝔤` of semisimple elements), provided a self-dual measure for `b|_𝔤` exists.
`ĵ(0, ·)` is defined by an epsilon (`jHat`): any `j` with `IsJHat` is continuous on `𝔤_reg = 𝔤`
and satisfies `∫ f j = f̂(0) = ∫ f` for all test functions; testing against the indicator of a small
compact open neighbourhood of a point (Haar measure is positive on nonempty open sets) gives
`j = 1` everywhere.  Without a self-dual measure `selfDualHaar = 0` and `ĵ(0, ·)` would be an
arbitrary continuous function. -/
theorem jHat_zeroOrbit_eq_one (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A)
    (b : LinearMap.BilinForm F A) (ψ : NontrivialAddChar F)
    (hsd : ∃ μ, IsSelfDual μ (restrictForm 𝔤 b) ψ)
    (hreg : ∀ X : ↥𝔤, IsRegularSS 𝔤 (X : A)) {X : A} (hX : X ∈ 𝔤) :
    jHat G 𝔤 b ψ (zeroOrbit G 𝔤) X = 1 := by
  haveI := measurableSingletonClass_lie 𝔤
  haveI := locallyCompactSpace_lie 𝔤
  haveI : T2Space A := t2Space_of_moduleTopology F A
  haveI : TotallyDisconnectedSpace A := totallyDisconnectedSpace_of_moduleTopology F A
  have hJ : ∃ j, IsJHat G 𝔤 b ψ (zeroOrbit G 𝔤) j := exists_isJHat_zeroOrbit G 𝔤 b ψ
  have hμ : (selfDualHaar 𝔤 b ψ).IsAddHaarMeasure := by
    unfold selfDualHaar selfDualMeasure
    rw [dite_eq_left_of_eq_true (eq_true hsd)]
    exact hsd.choose_spec.1
  obtain ⟨hjc, -, hjint⟩ := hJ.choose_spec
  have hjcont : Continuous hJ.choose := by
    exact continuousOn_univ.mp (hjc.mono fun Y _ => hreg Y)
  -- `∫ f j = ∫ f` for every test function
  have key : ∀ f : ↥𝔤 → ℂ, IsTestFn f →
      ∫ Y, f Y * hJ.choose Y ∂(selfDualHaar 𝔤 b ψ) = ∫ Y, f Y ∂(selfDualHaar 𝔤 b ψ) := by
    intro f hf
    rw [← hjint f hf, orbitMeasure_zeroOrbit, integral_dirac]
    simp [fourierLie, fourierWRT]
  unfold jHat
  rw [dite_eq_left_of_eq_true (eq_true hJ), dite_eq_left_of_eq_true (eq_true hX)]
  set j := hJ.choose
  set μ := selfDualHaar 𝔤 b ψ
  set X₀ : ↥𝔤 := ⟨X, hX⟩
  by_contra hne
  have hz : j X₀ - 1 ≠ 0 := sub_ne_zero.mpr hne
  set ε := ‖j X₀ - 1‖ / 2 with hεdef
  have hε : 0 < ε := by have := norm_pos_iff.mpr hz; positivity
  have hU : IsOpen (j ⁻¹' Metric.ball (j X₀) ε) := Metric.isOpen_ball.preimage hjcont
  obtain ⟨V, hVc, hVo, hXV, hVU⟩ := exists_isCompact_isClopen_between isCompact_singleton hU
    (Set.singleton_subset_iff.mpr (Set.mem_preimage.mpr (Metric.mem_ball_self hε)))
  have hX₀V : X₀ ∈ V := hXV rfl
  have hf : IsTestFn (V.indicator (1 : ↥𝔤 → ℂ)) := by
    refine ⟨?_, HasCompactSupport.intro' hVc hVc.isClosed fun x hx => Set.indicator_of_notMem hx _⟩
    rw [← LocallyConstant.coe_charFn ℂ hVo]
    exact (LocallyConstant.charFn ℂ hVo).isLocallyConstant
  have hVm : MeasurableSet V := hVo.isOpen.measurableSet
  have e1 : ∫ Y, V.indicator (1 : ↥𝔤 → ℂ) Y * j Y ∂μ = ∫ Y in V, j Y ∂μ := by
    rw [← integral_indicator hVm]
    congr 1
    funext Y
    by_cases hY : Y ∈ V <;> simp [hY]
  have e2 : ∫ Y, V.indicator (1 : ↥𝔤 → ℂ) Y ∂μ = (μ.real V : ℂ) := by
    rw [integral_indicator hVm]
    simp only [Pi.one_apply]
    rw [setIntegral_const]
    simp
  have h1 := key _ hf
  rw [e1, e2] at h1
  have hint : IntegrableOn j V μ := hjcont.continuousOn.integrableOn_compact hVc
  have e3 : ∫ Y in V, (j Y - j X₀) ∂μ = -((μ.real V : ℂ) * (j X₀ - 1)) := by
    rw [integral_sub hint (integrableOn_const hVc.measure_lt_top.ne), h1, setIntegral_const]
    simp only [Complex.real_smul]
    ring
  have hbound : ‖∫ Y in V, (j Y - j X₀) ∂μ‖ ≤ ε * μ.real V :=
    norm_setIntegral_le_of_norm_le_const hVc.measure_lt_top fun Y hY =>
      (mem_ball_iff_norm.mp (hVU hY)).le
  have hpos : 0 < μ.real V :=
    ENNReal.toReal_pos (hVo.isOpen.measure_ne_zero μ ⟨X₀, hX₀V⟩) hVc.measure_lt_top.ne
  rw [e3, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le] at hbound
  have : μ.real V * ‖j X₀ - 1‖ = 2 * (ε * μ.real V) := by rw [hεdef]; ring
  nlinarith


end Generic

section Plane

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- Even elements of the Clifford algebra of a line are scalars. -/
theorem even_scalar_of_finrank_one {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (hV : finrank K V = 1) {x : CliffordAlgebra Q}
    (hx : x ∈ evenOdd Q 0) : ∃ c, x = algebraMap K _ c := by
  obtain ⟨e, -, he⟩ := finrank_eq_one_iff'.mp hV
  choose co hco using he
  have hι : ∀ u : V, ι Q u = co u • ι Q e := fun u => by rw [← map_smul, hco]
  induction x, hx using even_induction with
  | algebraMap r => exact ⟨r, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, (map_add _ _ _).symm⟩
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    refine ⟨co m₁ * co m₂ * Q e * c, ?_⟩
    rw [hι m₁, hι m₂, smul_mul_smul_comm, ι_sq_scalar, smul_mul_assoc, ← map_mul,
      Algebra.smul_def, ← map_mul]
    congr 1
    ring

/-- Even elements of the Clifford algebra of a plane commute (`C⁺(V) = K ⊕ K e₀e₁`). -/
theorem even_comm_of_finrank_two {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {Q : QuadraticForm K V} (hV : finrank K V = 2) {x y : CliffordAlgebra Q}
    (hx : x ∈ evenOdd Q 0) (hy : y ∈ evenOdd Q 0) : x * y = y * x := by
  obtain ⟨e, he⟩ := exists_orthogonal_basis_fin_two Q hV
  obtain ⟨a, b, rfl⟩ := exists_eq_smul_one_add_smul_of_even e he _ hx
  obtain ⟨c, c', rfl⟩ := exists_eq_smul_one_add_smul_of_even e he _ hy
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one]
  module

/-- An orthogonal basis vector of a nondegenerate plane is anisotropic. -/
theorem Q_basis_ne_zero {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (hnd : IsNondeg Q) (e : Basis (Fin 2) K V) (he : ∀ i j, i ≠ j → bform Q (e i) (e j) = 0)
    (i : Fin 2) : Q (e i) ≠ 0 := by
  intro h0
  have hb : ∀ y, bform Q (e i) y = 0 := by
    intro y
    rw [← e.sum_repr y, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have : bform Q (e i) (e i) = Q (e i) := QuadraticMap.associated_eq_self_apply K Q (e i)
      rw [this, h0, mul_zero]
    · rw [he i j hij, mul_zero]
  exact e.ne_zero i ((isNondeg_iff Q).mp hnd (e i) hb)

/-- For an orthogonal basis of a plane, `(e₀e₁)² = -q(e₀)q(e₁)`. -/
theorem omega_sq {V : Type*} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (e : Basis (Fin 2) K V) (he : ∀ i j, i ≠ j → bform Q (e i) (e j) = 0) :
    (ι Q (e 0) * ι Q (e 1)) * (ι Q (e 0) * ι Q (e 1)) =
      algebraMap K _ (-(Q (e 0) * Q (e 1))) := by
  have h10 : ι Q (e 1) * ι Q (e 0) = -(ι Q (e 0) * ι Q (e 1)) := by
    have h1 := ι_mul_ι_add_swap (Q := Q) (e 1) (e 0)
    have hb : bform Q (e 1) (e 0) = 0 := he 1 0 (by decide)
    rw [polar_eq_two_mul_bform, hb, mul_zero, (algebraMap K (CliffordAlgebra Q)).map_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  calc (ι Q (e 0) * ι Q (e 1)) * (ι Q (e 0) * ι Q (e 1))
      = ι Q (e 0) * (ι Q (e 1) * ι Q (e 0)) * ι Q (e 1) := by simp only [mul_assoc]
    _ = -((ι Q (e 0) * ι Q (e 0)) * (ι Q (e 1) * ι Q (e 1))) := by
        rw [h10]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = _ := by rw [ι_sq_scalar, ι_sq_scalar, ← map_mul, ← map_neg]

end Plane

end HypVAux

/-! ## The zero orbit on an abelian Lie algebra -/

section ZeroOrbit

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {A : Type*} [Ring A] [Algebra F A]
  [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]

/-- **`ĵ(0, X) = 1` at regular semisimple `X`**, when `b|_𝔤` is nondegenerate and `𝔤_reg` is
open: the constant `1` represents `f ↦ f̂(0)` (`isJHat_zeroOrbit_one`), and two representatives
agree on the open regular set (`eqOn_of_isJHat`). -/
theorem jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A)
    (b : LinearMap.BilinForm F A) (ψ : NontrivialAddChar F)
    (hnd : (restrictForm 𝔤 b).Nondegenerate) (hopen : IsOpen {Y : ↥𝔤 | IsRegularSS 𝔤 (Y : A)})
    {X : A} (hX : X ∈ 𝔤) (hXr : IsRegularSS 𝔤 X) :
    jHat G 𝔤 b ψ (HypVAux.zeroOrbit G 𝔤) X = 1 := by
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔤
  have := isModuleTopology_lieSubalgebra 𝔤
  have := t2Space_of_moduleTopology F A
  have := isTopologicalAddGroup_lieSubalgebra 𝔤
  have hsd := isSelfDual_selfDualHaar_of_nondegenerate 𝔤 hnd ψ
  have := hsd.1
  have hj1 : IsJHat G 𝔤 b ψ (HypVAux.zeroOrbit G 𝔤) (fun _ => 1) :=
    HypVAux.isJHat_zeroOrbit_one G 𝔤 b ψ
  have hex : ∃ j, IsJHat G 𝔤 b ψ (HypVAux.zeroOrbit G 𝔤) j := ⟨_, hj1⟩
  unfold jHat
  rw [dite_eq_left hex, dite_eq_left hX]
  exact eqOn_of_isJHat hsd hex.choose_spec hj1 hopen le_rfl
    (show (⟨X, hX⟩ : ↥𝔤) ∈ {Y : ↥𝔤 | IsRegularSS 𝔤 (Y : A)} from hXr)

omit [PAdicField F] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A] in
/-- **On an abelian `𝔤` the zero orbit is regular**: every centralizer is `𝔤`, so
`rank 𝔤 = dim 𝔤 = dim 𝔤_0`. -/
theorem zeroOrbit_mem_nilReg_of_isLieAbelian {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) (hab : IsLieAbelian 𝔤) :
    HypVAux.zeroOrbit G 𝔤 ∈ NilReg G 𝔤 := by
  refine (mk_mem_nilReg_iff hG _).mpr ?_
  have hc : ∀ X : ↥𝔤, lieCentralizer 𝔤 (X : A) = 𝔤 := fun X => by
    ext Y
    rw [mem_lieCentralizer]
    exact ⟨fun h => h.1, fun h => ⟨h, isLieAbelian_iff_forall_commute.mp hab _ X.2 _ h⟩⟩
  refine ⟨zero_mem _, IsNilpotent.zero, ?_⟩
  have hr : lieRank 𝔤 = Module.finrank F ↥𝔤 := by
    have hf : ∀ X : ↥𝔤, Module.finrank F ↥(lieCentralizer 𝔤 (X : A)) = Module.finrank F ↥𝔤 :=
      fun X => by rw [hc X]
    unfold lieRank
    simp only [hf, ciInf_const]
  rw [hr, lieCentralizer_zero]

/-- If every element of `𝔥` is regular semisimple, `0` is the only nilpotent element of `𝔥`, so
`NilOrbit H 𝔥` is a subsingleton. -/
theorem subsingleton_nilOrbit_of_forall_isRegularSS {H : Subgroup Aˣ} {𝔥 : LieSubalgebra F A}
    (hreg : ∀ X : ↥𝔥, IsRegularSS 𝔥 (X : A)) : Subsingleton (NilOrbit H 𝔥) := ⟨fun O₁ O₂ => by
  induction O₁ using Quotient.inductionOn with | h X => ?_
  induction O₂ using Quotient.inductionOn with | h Y => ?_
  exact congrArg _ (Subtype.ext
    ((eq_zero_of_isSS_of_isNilpotent (hreg ⟨X.1, X.2.1⟩).1 X.2.2).trans
      (eq_zero_of_isSS_of_isNilpotent (hreg ⟨Y.1, Y.2.1⟩).1 Y.2.2).symm))⟩

/-- If every element of `𝔥` is regular semisimple, every nilpotent orbit of `𝔥` is regular. -/
theorem mem_nilReg_of_forall_isRegularSS {H : Subgroup Aˣ} {𝔥 : LieSubalgebra F A}
    (hH : ∀ g ∈ H, ∀ Y ∈ 𝔥, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔥)
    (hreg : ∀ X : ↥𝔥, IsRegularSS 𝔥 (X : A)) (O : NilOrbit H 𝔥) : O ∈ NilReg H 𝔥 := by
  have := subsingleton_nilOrbit_of_forall_isRegularSS (H := H) hreg
  rw [Subsingleton.elim O (HypVAux.zeroOrbit H 𝔥)]
  exact zeroOrbit_mem_nilReg_of_isLieAbelian hH
    (lieCentralizer_zero (𝔤 := 𝔥) ▸ (hreg 0).2)

/-- If every element of `𝔤_x` is regular semisimple, each coefficient of a local expansion of `θ`
at `x` equals `θ x`. -/
theorem HasGermExpansion.coeff_eq {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {θ : ↥G → ℂ} {x : ↥G}
    (hreg : ∀ X : ↥(lieCentralizer 𝔤 ((x : Aˣ) : A)),
      IsRegularSS (lieCentralizer 𝔤 ((x : Aˣ) : A)) (X : A))
    (hnd : (restrictForm (lieCentralizer 𝔤 ((x : Aˣ) : A)) b).Nondegenerate)
    {c} (hc : HasGermExpansion G 𝔤 b ψ θ x c) (O) : c O = θ x := by
  have := subsingleton_nilOrbit_of_forall_isRegularSS (H := grpCentralizer G x) hreg
  have hopen : IsOpen {Y : ↥(lieCentralizer 𝔤 ((x : Aˣ) : A)) |
      IsRegularSS (lieCentralizer 𝔤 ((x : Aˣ) : A)) (Y : A)} := by
    rw [show {Y : ↥(lieCentralizer 𝔤 ((x : Aˣ) : A)) |
      IsRegularSS (lieCentralizer 𝔤 ((x : Aˣ) : A)) (Y : A)} = Set.univ from
      Set.eq_univ_of_forall fun X => hreg X]
    exact isOpen_univ
  obtain ⟨-, ω, hω, hexp⟩ := hc
  have h0 := hexp 0 (mem_of_mem_nhds hω) (zero_mem _) (hreg 0) x (by rw [expA_zero_eq_one, mul_one])
  rw [finsum_eq_single _ (HypVAux.zeroOrbit _ _)
      (fun O' hO' => (hO' (Subsingleton.elim _ _)).elim),
    jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen _ _ _ ψ hnd hopen (zero_mem _) (hreg 0),
    mul_one, ← Subsingleton.elim O (HypVAux.zeroOrbit _ _)] at h0
  exact h0.symm

/-- With every element of `𝔤_x` regular semisimple, a function with an expansion at `x` is
constant on `x · exp(𝔤_x)` near `x`. -/
theorem HasGermExpansion.eventually_eq {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {θ : ↥G → ℂ} {x : ↥G}
    (hreg : ∀ X : ↥(lieCentralizer 𝔤 ((x : Aˣ) : A)),
      IsRegularSS (lieCentralizer 𝔤 ((x : Aˣ) : A)) (X : A))
    (hnd : (restrictForm (lieCentralizer 𝔤 ((x : Aˣ) : A)) b).Nondegenerate)
    {c} (hc : HasGermExpansion G 𝔤 b ψ θ x c) :
    ∀ᶠ X in 𝓝 (0 : A), X ∈ lieCentralizer 𝔤 ((x : Aˣ) : A) →
      ∀ y : ↥G, ((y : Aˣ) : A) = ((x : Aˣ) : A) * expA F X → θ y = θ x := by
  have := subsingleton_nilOrbit_of_forall_isRegularSS (H := grpCentralizer G x) hreg
  have hopen : IsOpen {Y : ↥(lieCentralizer 𝔤 ((x : Aˣ) : A)) |
      IsRegularSS (lieCentralizer 𝔤 ((x : Aˣ) : A)) (Y : A)} := by
    rw [show {Y : ↥(lieCentralizer 𝔤 ((x : Aˣ) : A)) |
      IsRegularSS (lieCentralizer 𝔤 ((x : Aˣ) : A)) (Y : A)} = Set.univ from
      Set.eq_univ_of_forall fun X => hreg X]
    exact isOpen_univ
  have h0 := HasGermExpansion.coeff_eq hreg hnd hc (HypVAux.zeroOrbit _ _)
  obtain ⟨-, ω, hω, hexp⟩ := hc
  filter_upwards [hω] with X hXω hX y hy
  rw [hexp X hXω hX (hreg ⟨X, hX⟩) y hy, finsum_eq_single _ (HypVAux.zeroOrbit _ _)
    (fun O' hO' => (hO' (Subsingleton.elim _ _)).elim),
    jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen _ _ _ ψ hnd hopen hX (hreg ⟨X, hX⟩),
    mul_one, h0]

/-- If every element of `𝔤_x` is regular semisimple, the germ of a quasi-character at `x` equals
its value `θ x`. -/
theorem IsQuasiCharacter.germ_eq {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {θ : ↥G → ℂ} {x : ↥G}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤)
    (hreg : ∀ X : ↥(lieCentralizer 𝔤 ((x : Aˣ) : A)),
      IsRegularSS (lieCentralizer 𝔤 ((x : Aˣ) : A)) (X : A))
    (hnd : (restrictForm (lieCentralizer 𝔤 ((x : Aˣ) : A)) b).Nondegenerate)
    (hx : IsSS F ((x : Aˣ) : A)) (hθ : IsQuasiCharacter G 𝔤 b ψ θ) (O) :
    germ G 𝔤 b ψ θ x O = θ x := by
  have hE := hθ.2 x hx
  unfold germ
  rw [ite_eq_left_of_eq_true _ _ (eq_true (mem_nilReg_of_forall_isRegularSS
    (fun g hg X hX => conj_mem_lieCentralizer hG hg hX) hreg O)),
    dite_eq_left_of_eq_true (eq_true hE)]
  exact HasGermExpansion.coeff_eq hreg hnd hE.choose_spec O

/-- A function constant near `x` on `x · exp(𝔤_x)` has the constant expansion there when every
element of `𝔤_x` is regular semisimple. -/
theorem hasGermExpansion_const {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {θ : ↥G → ℂ} {x : ↥G}
    (hreg : ∀ X : ↥(lieCentralizer 𝔤 ((x : Aˣ) : A)),
      IsRegularSS (lieCentralizer 𝔤 ((x : Aˣ) : A)) (X : A))
    (hnd : (restrictForm (lieCentralizer 𝔤 ((x : Aˣ) : A)) b).Nondegenerate) {a : ℂ}
    (h : ∀ᶠ X in 𝓝 (0 : A), X ∈ lieCentralizer 𝔤 ((x : Aˣ) : A) →
      ∀ y : ↥G, ((y : Aˣ) : A) = ((x : Aˣ) : A) * expA F X → θ y = a) :
    HasGermExpansion G 𝔤 b ψ θ x (fun _ => a) := by
  have := subsingleton_nilOrbit_of_forall_isRegularSS (H := grpCentralizer G x) hreg
  have hopen : IsOpen {Y : ↥(lieCentralizer 𝔤 ((x : Aˣ) : A)) |
      IsRegularSS (lieCentralizer 𝔤 ((x : Aˣ) : A)) (Y : A)} := by
    rw [show {Y : ↥(lieCentralizer 𝔤 ((x : Aˣ) : A)) |
      IsRegularSS (lieCentralizer 𝔤 ((x : Aˣ) : A)) (Y : A)} = Set.univ from
      Set.eq_univ_of_forall fun X => hreg X]
    exact isOpen_univ
  refine ⟨Set.toFinite _, _, h, fun X hXω hX _ y hy => ?_⟩
  rw [hXω hX y hy, finsum_eq_single _ (HypVAux.zeroOrbit _ _)
    (fun O' hO' => (hO' (Subsingleton.elim _ _)).elim),
    jHat_zeroOrbit_eq_one_of_isRegularSS_of_isOpen _ _ _ ψ hnd hopen hX (hreg ⟨X, hX⟩),
    mul_one]

end ZeroOrbit

end GSpinGGP
