/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.GSpinExp
import GSpinGGP.Foundations.OrbitChart
import GSpinGGP.GGP.RegularNilpotentConverse
import GSpinGGP.Literature.BPRegNilVanish
import GSpinGGP.TraceFormula.JHatCentralRestrict

/-!
# Vanishing of regular nilpotent orbital integrals on an odd `so(U)` factor

This file descends `bp_eq_3_4_6_gspin` (`Literature/BPRegNilVanish.lean`, BP (3.4.6) on `gspin(U)`
with BP's split-Cartan hypothesis) to `so(U)` (`soSub Q`) and combines it with the algebraic lemmas
in `GGP/SplitCartanOdd.lean`:

* `isOrbitMeasure_unique_gspin`: uniqueness of Kirillov-normalized orbit measures on
  `(GSpin Q, gspin Q)`, from `MovedPart.exists_nhds_expA_mem_GSpin`,
  `eventually_mem_gspin_of_expA_mem`, and `IsOrbitMeasure.eq_of_eventually_conj_eq_orbitMap`.
* `exists_nilOrbitEquiv_soSub_gspin`: bijection `Nil(soSub Q) ≃ Nil(gspin Q)` preserving orbits as
  sets and preserving `NilReg`.
* `orbitMeasure_gspin_eq_map_soSub`: unconditionally (with no existence axiom), the chosen orbit
  measure on `gspin Q` is the pushforward of the chosen orbit measure on `soSub Q`.
* `quasiSplit_of_nilReg_soSub_nonempty`: `(NilReg (GSpin Q) (soSub Q)).Nonempty → IsQuasiSplitQF Q`.
* `sum_regNil_orbitMeasure_fourier_soSub_eq_zero`: descent of `bp_eq_3_4_6_gspin` from `gspin Q`
  to `soSub Q` by extending `f : ↥(soSub Q) → ℂ` via a compact-open cutoff `1_K` on the central
  summand `F · 1`.
* `sum_regNil_orbitMeasure_fourier_soSub_eq_zero_of_not_splits`: for any nondegenerate
  odd-dimensional quadratic space `(U, Q)` (with no quasi-splitness assumption) and any test
  function `f` on `soSub Q` vanishing off `{Y ∈ soSub Q | IsRegularSS (soSub Q) Y ∧
  ¬ (adV Q Y).charpoly.Splits}`, `∑ᶠ O ∈ NilReg (GSpin Q) (soSub Q), ∫ f̂ dμ_O = 0`.
-/

noncomputable section

open MeasureTheory Filter Topology Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. Uniqueness of orbit measures on `(GSpin Q, gspin Q)` and `(GSpin Q, soSub Q)` -/

private theorem eventually_conj_eq_orbitMap_gspin
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U] (Q : QuadraticForm F U)
    (X : ↥(gspin Q)) (C : Submodule F ↥(gspin Q))
    (hC : IsCompl C (LinearMap.ker (LieAlgebra.ad F ↥(gspin Q) X))) {U' : Set (CliffordAlgebra Q)}
    (hU' : U' ∈ 𝓝 (0 : CliffordAlgebra Q)) :
    ∀ᶠ k : ↥(GSpin Q) in 𝓝 1, ∃ Y : ↥C, ((Y : ↥(gspin Q)) : CliffordAlgebra Q) ∈ U' ∧
      ((k : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * (X : CliffordAlgebra Q) *
        (((k : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
          orbitMap F (X : CliffordAlgebra Q) ((Y : ↥(gspin Q)) : CliffordAlgebra Q) := by
  have hexp : ∀ᶠ Y in 𝓝 (0 : CliffordAlgebra Q), Y ∈ gspin Q →
      ∃ g ∈ GSpin Q, (g : CliffordAlgebra Q) = expA F Y := by
    obtain ⟨V, hV, hVG⟩ := MovedPart.exists_nhds_expA_mem_GSpin (F := F) Q
    filter_upwards [hV] with Y hYV hYg
    obtain ⟨g, hg⟩ := hVG Y hYV hYg
    exact ⟨g.val, g.property, hg⟩
  have hlog : ∀ᶠ Y in 𝓝 (0 : CliffordAlgebra Q), ∀ g ∈ GSpin Q,
      (g : CliffordAlgebra Q) = expA F Y → Y ∈ gspin Q := by
    filter_upwards [eventually_mem_gspin_of_expA_mem (F := F) Q] with Y hY g hg hgY
    exact hY ⟨g, hg⟩ hgY
  exact eventually_conj_eq_orbitMap F hexp hlog X C hC hU'

/-- **Uniqueness of the Kirillov-normalized orbit measure on `(GSpin Q, gspin Q)`**, proved from
the local exponential correspondence (`MovedPart.exists_nhds_expA_mem_GSpin`,
`eventually_mem_gspin_of_expA_mem`) and `IsOrbitMeasure.eq_of_eventually_conj_eq_orbitMap`. -/
theorem isOrbitMeasure_unique_gspin (ψ : NontrivialAddChar F)
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {Q : QuadraticForm F U} (O : NilOrbit (GSpin Q) (gspin Q))
    {μ ν : Measure ↥(gspin Q)}
    (hμ : IsOrbitMeasure (GSpin Q) (gspin Q) (cliffTraceBilin Q) ψ O μ)
    (hν : IsOrbitMeasure (GSpin Q) (gspin Q) (cliffTraceBilin Q) ψ O ν) : μ = ν :=
  IsOrbitMeasure.eq_of_eventually_conj_eq_orbitMap
    (fun g hg Y hY => conj_mem_gspin Q ⟨g, hg⟩ hY)
    (fun X _ C hC _ hU' => eventually_conj_eq_orbitMap_gspin Q X C hC hU') hμ hν

/-! ## 2. Central descent of orbits, `NilReg`, and `orbitMeasure` from `gspin Q` to `soSub Q` -/

private theorem span_one_central {U : Type*} [AddCommGroup U] [Module F U]
    (Q : QuadraticForm F U) :
    ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra Q)}, ∀ a : CliffordAlgebra Q, Commute Z a := by
  intro Z hZ a
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
  change (c • (1 : CliffordAlgebra Q)) * a = a * (c • (1 : CliffordAlgebra Q))
  simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

/-- **Orbit measures on `(GSpin(Q), so(Q))` are unique**: `gspin Q = F · 1 ⊕ soSub Q` with the
centre acting trivially, so the orbit charts of `soSub Q` are locally onto
(`eventually_conj_eq_orbitMap_of_commute_in`), and `IsOrbitMeasure.eq_of_eventually_conj_eq_orbitMap`
applies. -/
theorem isOrbitMeasure_unique_soSub (ψ : NontrivialAddChar F)
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {Q : QuadraticForm F U} (O : NilOrbit (GSpin Q) (soSub Q))
    {μ ν : Measure ↥(soSub Q)}
    (hμ : IsOrbitMeasure (GSpin Q) (soSub Q) (cliffTraceBilin Q) ψ O μ)
    (hν : IsOrbitMeasure (GSpin Q) (soSub Q) (cliffTraceBilin Q) ψ O ν) : μ = ν :=
  IsOrbitMeasure.eq_of_eventually_conj_eq_orbitMap
    (fun g hg Y hY => conj_mem_soSub ⟨g, hg⟩ hY)
    (fun X _ C hC _ hU => eventually_conj_eq_orbitMap_of_commute_in
      (gspin_eq_span_one_sup_soSub Q) (fun Z hZ a _ => span_one_central Q Z hZ a) (fun _ h => h.1)
      (fun X C hC _ hU => eventually_conj_eq_orbitMap_gspin Q X C hC hU) X C hC hU) hμ hν

private theorem span_one_isSS {U : Type*} [AddCommGroup U] [Module F U]
    (Q : QuadraticForm F U) :
    ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra Q)}, IsSS F Z := by
  intro Z hZ
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
  refine isSS_of_aeval_eq_zero (p := Polynomial.X - Polynomial.C c)
    (Polynomial.irreducible_X_sub_C c).squarefree ?_
  simp [Algebra.algebraMap_eq_smul_one]

/-- **Bijection `Nil(soSub Q) ≃ Nil(gspin Q)`** preserving orbits as sets and preserving `NilReg`.
Every nilpotent element of `gspin Q` has trace `0` (`cliffTrace_eq_zero_of_isNilpotent`), hence
lies in `soSub Q`. -/
theorem exists_nilOrbitEquiv_soSub_gspin
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (Q : QuadraticForm F U) :
    ∃ E : NilOrbit (GSpin Q) (soSub Q) ≃ NilOrbit (GSpin Q) (gspin Q),
      (∀ O, (Subtype.val '' nilOrbitSet (E O) : Set (CliffordAlgebra Q)) =
        Subtype.val '' nilOrbitSet O) ∧
      (∀ O, E O ∈ NilReg (GSpin Q) (gspin Q) ↔ O ∈ NilReg (GSpin Q) (soSub Q)) := by
  have hle : soSub Q ≤ gspin Q := fun _ h => h.1
  obtain ⟨E, hE⟩ := exists_nilOrbitEquiv_of_le (G := GSpin Q) hle fun N hNg hNn =>
    ⟨hNg, cliffTrace_eq_zero_of_isNilpotent Q hNn⟩
  refine ⟨E, hE, fun O => ?_⟩
  exact nilOrbitEquiv_mem_nilReg_iff (gspin_eq_span_one_sup_soSub Q) (disjoint_span_one_soSub Q)
    (span_one_central Q) (fun g hg _ hY => conj_mem_soSub ⟨g, hg⟩ hY)
    (fun g hg _ hY => conj_mem_gspin Q ⟨g, hg⟩ hY) E hE O

/-- **Unconditional pushforward relation for `orbitMeasure`**: for matching orbits `O' ⊆ soSub Q`
and `O ⊆ gspin Q`, `orbitMeasure` on `gspin Q` equals the pushforward of `orbitMeasure` on
`soSub Q`. Needs no existence axiom: if an orbit measure exists on `soSub Q`, pushforward and
`isOrbitMeasure_unique_gspin` identify it; if none exists, `isOrbitMeasure_comap_of_central_in`
rules one out on `gspin Q` as well, so both sides are `0`. -/
theorem orbitMeasure_gspin_eq_map_soSub (ψ : NontrivialAddChar F)
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (Q : QuadraticForm F U) {O' : NilOrbit (GSpin Q) (soSub Q)}
    {O : NilOrbit (GSpin Q) (gspin Q)}
    (hOO' : (Subtype.val '' nilOrbitSet O : Set (CliffordAlgebra Q)) =
      Subtype.val '' nilOrbitSet O') :
    orbitMeasure (GSpin Q) (gspin Q) (cliffTraceBilin Q) ψ O =
      (orbitMeasure (GSpin Q) (soSub Q) (cliffTraceBilin Q) ψ O').map
        (fun m : ↥(soSub Q) => (⟨(m : CliffordAlgebra Q), m.property.1⟩ : ↥(gspin Q))) := by
  have hle : soSub Q ≤ gspin Q := fun _ h => h.1
  by_cases h' : ∃ μ', IsOrbitMeasure (GSpin Q) (soSub Q) (cliffTraceBilin Q) ψ O' μ'
  · have hμ' : IsOrbitMeasure (GSpin Q) (soSub Q) (cliffTraceBilin Q) ψ O'
        (orbitMeasure (GSpin Q) (soSub Q) (cliffTraceBilin Q) ψ O') := by
      unfold orbitMeasure; rw [dite_eq_left h']; exact h'.choose_spec
    have hmap : IsOrbitMeasure (GSpin Q) (gspin Q) (cliffTraceBilin Q) ψ O
        ((orbitMeasure (GSpin Q) (soSub Q) (cliffTraceBilin Q) ψ O').map
          fun m : ↥(soSub Q) => (⟨(m : CliffordAlgebra Q), hle m.property⟩ : ↥(gspin Q))) :=
      isOrbitMeasure_map_of_central ψ (gspin_eq_span_one_sup_soSub Q)
        (disjoint_span_one_soSub Q) (span_one_central Q)
        (fun Z hZ Y hY => cliffTraceBilin_span_one_soSub Q hZ hY)
        (fun g hg _ hY => conj_mem_soSub ⟨g, hg⟩ hY) hle hOO' hμ'
    have h : ∃ μ, IsOrbitMeasure (GSpin Q) (gspin Q) (cliffTraceBilin Q) ψ O μ := ⟨_, hmap⟩
    have hμ : IsOrbitMeasure (GSpin Q) (gspin Q) (cliffTraceBilin Q) ψ O
        (orbitMeasure (GSpin Q) (gspin Q) (cliffTraceBilin Q) ψ O) := by
      unfold orbitMeasure; rw [dite_eq_left h]; exact h.choose_spec
    exact isOrbitMeasure_unique_gspin ψ O hμ hmap
  · have h : ¬ ∃ μ, IsOrbitMeasure (GSpin Q) (gspin Q) (cliffTraceBilin Q) ψ O μ := by
      rintro ⟨μ, hμ⟩
      exact h' ⟨_, isOrbitMeasure_comap_of_central_in ψ (gspin_eq_span_one_sup_soSub Q)
        (fun Z hZ a _ => span_one_central Q Z hZ a) hle hOO' hμ⟩
    simp [orbitMeasure, h, h']

/-- **Regular nilpotent orbits of `soSub Q` exist only when `Q` is quasi-split** (from
`quasiSplit_of_nilReg_nonempty` on `gspin Q` via `exists_nilOrbitEquiv_soSub_gspin`). -/
theorem quasiSplit_of_nilReg_soSub_nonempty
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {Q : QuadraticForm F U} (hQ : IsNondeg Q)
    (h : (NilReg (GSpin Q) (soSub Q)).Nonempty) : IsQuasiSplitQF Q := by
  obtain ⟨E, -, hEreg⟩ := exists_nilOrbitEquiv_soSub_gspin (F := F) Q
  obtain ⟨O, hO⟩ := h
  exact quasiSplit_of_nilReg_nonempty Q hQ ⟨E O, (hEreg O).mpr hO⟩

/-! ## 3. Descent of BP (3.4.6) from `gspin Q` to `soSub Q` -/

private theorem finsum_const_mul_eq_zero_iff {ι : Type*} (a : ℂ) (ha : a ≠ 0) (f : ι → ℂ) :
    (∑ᶠ i, a * f i) = 0 ↔ (∑ᶠ i, f i) = 0 := by
  have hsupp : Function.support (fun i => a * f i) = Function.support f := by
    ext i
    simp [Function.mem_support, ha]
  by_cases hfin : (Function.support f).Finite
  · have hfin' : (Function.support fun i => a * f i).Finite := hsupp ▸ hfin
    rw [finsum_eq_sum _ hfin', finsum_eq_sum _ hfin]
    have htoFinset : hfin'.toFinset = hfin.toFinset := by
      ext i; simp [hsupp]
    rw [htoFinset, ← Finset.mul_sum, mul_eq_zero, or_iff_right ha]
  · have hfin' : ¬ (Function.support fun i => a * f i).Finite := hsupp ▸ hfin
    rw [finsum_of_infinite_support hfin', finsum_of_infinite_support hfin]

/-- **Descent of `bp_eq_3_4_6_gspin` from `gspin Q` to `soSub Q`**: for a split odd-dimensional
space `(U, Q)` with split family `w_{-k..k}`, if `f` is a test function on `soSub Q` vanishing off
regular semisimple elements not `GSpin(Q)`-conjugate into `splitCartanSo Q w k`, then
`∑_{O ∈ Nil_reg(soSub Q)} ∫ f̂ dμ_O = 0`. -/
theorem sum_regNil_orbitMeasure_fourier_soSub_eq_zero (ψ : NontrivialAddChar F)
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {Q : QuadraticForm F U} (hQ : IsNondeg Q)
    {w : ℤ → U} {ν : F} {k : ℕ} (hν : ν ≠ 0) (hw : IsSplitFamily Q w ν k)
    (hdim : finrank F U = 2 * k + 1)
    (f : ↥(soSub Q) → ℂ) (hf : IsTestFn f)
    (hsupp : ∀ Y : ↥(soSub Q), f Y ≠ 0 →
      IsRegularSS (soSub Q) (Y : CliffordAlgebra Q) ∧
      ∀ g ∈ GSpin Q, (g : CliffordAlgebra Q) * (Y : CliffordAlgebra Q) *
        (↑g⁻¹ : CliffordAlgebra Q) ∉ splitCartanSo Q w k) :
    ∑ᶠ O ∈ NilReg (GSpin Q) (soSub Q),
      ∫ X, fourierLie (soSub Q) (cliffTraceBilin Q) ψ f X
        ∂(orbitMeasure (GSpin Q) (soSub Q) (cliffTraceBilin Q) ψ O) = 0 := by
  let 𝔥 : LieSubalgebra F (CliffordAlgebra Q) := gspin Q
  let 𝔪 : LieSubalgebra F (CliffordAlgebra Q) := soSub Q
  let 𝔷 : Submodule F (CliffordAlgebra Q) := Submodule.span F {(1 : CliffordAlgebra Q)}
  let b := cliffTraceBilin Q
  have hle : 𝔪 ≤ 𝔥 := fun _ h => h.1
  have hsum : 𝔥.toSubmodule = 𝔷 ⊔ 𝔪.toSubmodule := gspin_eq_span_one_sup_soSub Q
  have hdisj : Disjoint 𝔷 𝔪.toSubmodule := disjoint_span_one_soSub Q
  have hcen : ∀ Z ∈ 𝔷, ∀ a ∈ 𝔥, Commute Z a := fun Z hZ a _ => span_one_central Q Z hZ a
  have hss : ∀ Z ∈ 𝔷, IsSS F Z := span_one_isSS Q
  have horth : ∀ Z ∈ 𝔷, ∀ Y ∈ 𝔪, b Z Y = 0 := fun Z hZ Y hY =>
    cliffTraceBilin_span_one_soSub Q hZ hY
  have hnd𝔥 : (restrictForm 𝔥 b).Nondegenerate :=
    restrictForm_cliffTraceBilin_gspin_nondegenerate hQ
  have hnd𝔪 : (restrictForm 𝔪 b).Nondegenerate :=
    restrictForm_cliffTraceBilin_soSub_nondegenerate hQ
  -- Topology and self-dual Haar measures
  haveI := t2Space_of_moduleTopology F (CliffordAlgebra Q)
  haveI := isTopologicalRing_of_moduleTopology F (CliffordAlgebra Q)
  haveI := isModuleTopology_lieSubalgebra 𝔥
  haveI := isModuleTopology_lieSubalgebra 𝔪
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔥
  haveI := isTopologicalAddGroup_lieSubalgebra 𝔪
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔥
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology 𝔪
  haveI := submodule_isModuleTopology 𝔷
  haveI := submodule_isTopologicalAddGroup 𝔷
  obtain ⟨_, _, _, _, _⟩ := submodule_topology 𝔷
  letI : MeasurableSpace ↥𝔷 := borel ↥𝔷
  haveI : BorelSpace ↥𝔷 := ⟨rfl⟩
  have hsd𝔥 := isSelfDual_selfDualHaar_of_nondegenerate 𝔥 hnd𝔥 ψ
  have hsd𝔪 := isSelfDual_selfDualHaar_of_nondegenerate 𝔪 hnd𝔪 ψ
  haveI := hsd𝔥.1
  haveI := hsd𝔪.1
  set lam : Measure ↥𝔷 := Measure.addHaar
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_prod_of_isCompl hsum hdisj
  have hΦc : Continuous Φ := IsModuleTopology.continuous_of_linearMap Φ.toLinearMap
  have hΦc' : Continuous Φ.symm := IsModuleTopology.continuous_of_linearMap Φ.symm.toLinearMap
  let eΦ : (↥𝔷 × ↥𝔪) ≃ₜ ↥𝔥 := ⟨Φ.toEquiv, hΦc, hΦc'⟩
  let mΦ := eΦ.toMeasurableEquiv
  set νm : Measure ↥𝔥 := (lam.prod (selfDualHaar 𝔪 b ψ)).map mΦ
  haveI : (lam.prod (selfDualHaar 𝔪 b ψ)).IsAddHaarMeasure := inferInstance
  haveI : νm.IsAddHaarMeasure :=
    Φ.toAddEquiv.isAddHaarMeasure_map (lam.prod (selfDualHaar 𝔪 b ψ)) hΦc hΦc'
  have hκ := Measure.isAddLeftInvariant_eq_smul (selfDualHaar 𝔥 b ψ) νm
  set κ := Measure.addHaarScalarFactor (selfDualHaar 𝔥 b ψ) νm
  have hκ0 : κ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hκ
    exact (Measure.IsAddHaarMeasure.toIsOpenPosMeasure (μ := (selfDualHaar 𝔥 b ψ))).open_pos
        Set.univ isOpen_univ
      Set.univ_nonempty (by rw [hκ]; rfl)
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ0
  -- Cutoff `φ = 1_K` on `𝔷 = F · 1`
  obtain ⟨K, hKc, hKo, h0K, -⟩ := exists_isCompact_isClopen_between
    (isCompact_singleton (x := (0 : ↥𝔷))) isOpen_univ (Set.subset_univ _)
  set φ : ↥𝔷 → ℂ := K.indicator 1 with hφdef
  have hφlc : IsLocallyConstant φ := by
    rw [hφdef, ← LocallyConstant.coe_charFn ℂ hKo]
    exact (LocallyConstant.charFn ℂ hKo).isLocallyConstant
  have hφc : Continuous φ := hφlc.continuous
  have hKm : MeasurableSet K := hKo.isOpen.measurableSet
  set c : ℝ := lam.real K with hcdef
  have hc0 : (c : ℂ) ≠ 0 := by
    have h1 : 0 < lam K := hKo.isOpen.measure_pos lam ⟨0, h0K rfl⟩
    have h2 : lam K ≠ ⊤ := hKc.measure_lt_top.ne
    exact_mod_cast (ENNReal.toReal_pos h1.ne' h2).ne'
  have hφint : ∫ z, φ z ∂lam = c := by
    rw [hφdef, integral_indicator hKm]
    simp only [Pi.one_apply]
    rw [setIntegral_const]
    simp [hcdef]
  -- Lift `f` to `Fh : ↥𝔥 → ℂ` via `Φ`
  set F' : ↥𝔷 × ↥𝔪 → ℂ := fun p => φ p.1 * f p.2 with hF'def
  have hF's : HasCompactSupport F' := by
    refine HasCompactSupport.intro (hKc.prod hf.2.isCompact) fun p hp => ?_
    simp only [Set.mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · simp [hF'def, hφdef, hp]
    · simp [hF'def, image_eq_zero_of_notMem_tsupport hp]
  have hF'lc : IsLocallyConstant F' :=
    (hφlc.comp_continuous continuous_fst).comp₂ (hf.1.comp_continuous continuous_snd) (· * ·)
  set Fh : ↥𝔥 → ℂ := fun X => F' (Φ.symm X) with hFhdef
  have hFh : IsTestFn Fh := ⟨hF'lc.comp_continuous hΦc', hF's.comp_homeomorph eΦ.symm⟩
  -- Support of `Fh` satisfies BP's hypothesis on `gspin Q`
  have hFh_supp : ∀ Y : ↥𝔥, Fh Y ≠ 0 →
      IsRegularSS 𝔥 (Y : CliffordAlgebra Q) ∧
      ∀ g ∈ GSpin Q, (g : CliffordAlgebra Q) * (Y : CliffordAlgebra Q) *
        (↑g⁻¹ : CliffordAlgebra Q) ∉ splitCartanGSpin Q w k := by
    intro Y hYne
    set p := Φ.symm Y with hpdef
    have hYeq :
        (Y : CliffordAlgebra Q) = (p.1 : CliffordAlgebra Q) + (p.2 : CliffordAlgebra Q) := by
      have := hΦ p
      simpa [hpdef] using this
    have hf2 : f p.2 ≠ 0 := by
      intro hf0
      exact hYne (by simp [hFhdef, ← hpdef, hF'def, hf0])
    obtain ⟨hreg2, hnot2⟩ := hsupp p.2 hf2
    refine ⟨?_, ?_⟩
    · rw [hYeq]
      exact isRegularSS_central_add_of_isRegularSS_in hsum hcen p.1.property (hss _ p.1.property)
        p.2.property hreg2
    · intro g hg hmem
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp p.1.property
      have hconj : (g : CliffordAlgebra Q) * (Y : CliffordAlgebra Q) * (↑g⁻¹ : CliffordAlgebra Q) =
          a • (1 : CliffordAlgebra Q) +
            (g : CliffordAlgebra Q) * (p.2 : CliffordAlgebra Q) * (↑g⁻¹ : CliffordAlgebra Q) := by
        rw [hYeq, ← ha, mul_add, add_mul]
        have hc : (g : CliffordAlgebra Q) * (a • (1 : CliffordAlgebra Q)) *
            (↑g⁻¹ : CliffordAlgebra Q) = a • (1 : CliffordAlgebra Q) := by
          simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        rw [hc]
      rw [hconj, mem_splitCartanGSpin_smul_one_add_iff a (conj_mem_soSub ⟨g, hg⟩ p.2.property)]
        at hmem
      exact hnot2 g hg hmem
  -- Fourier transform of `Fh` restricted to `𝔪 = soSub Q`
  have hfour : ∀ Y' : ↥𝔪, fourierLie 𝔥 b ψ Fh ⟨(Y' : CliffordAlgebra Q), hle Y'.property⟩ =
      ((κ : ℂ) * (c : ℂ)) * fourierLie 𝔪 b ψ f Y' := by
    intro Y'
    unfold fourierLie fourierWRT
    change ∫ W, Fh W * ψ (restrictForm 𝔥 b W ⟨(Y' : CliffordAlgebra Q), hle Y'.property⟩)
        ∂(selfDualHaar 𝔥 b ψ) = _
    rw [hκ, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
      integral_map_equiv mΦ, mul_assoc]
    congr 1
    have e : ∀ x : ↥𝔷 × ↥𝔪,
        Fh (mΦ x) * ψ (restrictForm 𝔥 b (mΦ x) ⟨(Y' : CliffordAlgebra Q), hle Y'.property⟩) =
          φ x.1 * (f x.2 * ψ (restrictForm 𝔪 b x.2 Y')) := fun x => by
      change F' (Φ.symm (Φ x)) * ψ (b ((Φ x : ↥𝔥) : CliffordAlgebra Q) (Y' : CliffordAlgebra Q)) =
        φ x.1 * (f x.2 * ψ (b (x.2 : CliffordAlgebra Q) (Y' : CliffordAlgebra Q)))
      rw [Φ.symm_apply_apply, hΦ, map_add, LinearMap.add_apply,
        horth _ x.1.property _ Y'.property, zero_add, hF'def]
      ring
    rw [integral_congr_ae (Eventually.of_forall e),
      integral_prod_mul (L := ℂ) φ (fun y => f y * ψ (restrictForm 𝔪 b y Y')), hφint]
  -- Apply `bp_eq_3_4_6_gspin` to `Fh` and pull back along `E : Nil(soSub Q) ≃ Nil(gspin Q)`
  have hbp := bp_eq_3_4_6_gspin ψ hQ hν hw hdim Fh hFh hFh_supp
  obtain ⟨E, hEset, hEreg⟩ := exists_nilOrbitEquiv_soSub_gspin (F := F) Q
  have hterm : ∀ O' : NilOrbit (GSpin Q) 𝔪,
      (∫ X, fourierLie 𝔥 b ψ Fh X ∂(orbitMeasure (GSpin Q) 𝔥 b ψ (E O'))) =
        ((κ : ℂ) * (c : ℂ)) *
          (∫ X, fourierLie 𝔪 b ψ f X ∂(orbitMeasure (GSpin Q) 𝔪 b ψ O')) := by
    intro O'
    rw [orbitMeasure_gspin_eq_map_soSub ψ Q (hEset O'),
      (measurableEmbedding_inclusion (F := F) hle).integral_map]
    simp_rw [hfour]
    exact integral_const_mul _ _
  have hrew : (∑ᶠ O ∈ NilReg (GSpin Q) 𝔥,
      ∫ X, fourierLie 𝔥 b ψ Fh X ∂(orbitMeasure (GSpin Q) 𝔥 b ψ O)) =
      ∑ᶠ O' : NilOrbit (GSpin Q) 𝔪,
        ((κ : ℂ) * (c : ℂ)) * ∑ᶠ (_ : O' ∈ NilReg (GSpin Q) 𝔪),
          ∫ X, fourierLie 𝔪 b ψ f X ∂(orbitMeasure (GSpin Q) 𝔪 b ψ O') := by
    rw [← finsum_comp_equiv E]
    refine finsum_congr fun O' => ?_
    by_cases hO' : O' ∈ NilReg (GSpin Q) 𝔪
    · have hEO' : E O' ∈ NilReg (GSpin Q) 𝔥 := (hEreg O').mpr hO'
      simp [hEO', hO', hterm O']
    · have hEO' : E O' ∉ NilReg (GSpin Q) 𝔥 := fun h => hO' ((hEreg O').mp h)
      simp [hO', hEO']
  rw [hrew] at hbp
  exact (finsum_const_mul_eq_zero_iff ((κ : ℂ) * (c : ℂ)) (mul_ne_zero hκc hc0) _).mp hbp

/-! ## 4. Odd-factor vanishing under the characteristic-polynomial non-splitting criterion -/

/-- **Combined odd-factor vanishing theorem on `soSub Q`:**
for *any* nondegenerate odd-dimensional quadratic space `(U, Q)` over `p`-adic `F` (no
quasi-splitness assumption!) and any test function `f : ↥(soSub Q) → ℂ` vanishing off
`{Y ∈ soSub Q | IsRegularSS (soSub Q) Y ∧ ¬ (adV Q Y).charpoly.Splits}`,
`∑_{O ∈ Nil_reg(soSub Q)} ∫ f̂ dμ_O = 0`.

Proof:
1. If `Nil_reg(soSub Q) = ∅`, the sum is `0`.
2. Otherwise `Nil_reg(soSub Q)` is nonempty, so `Q` is quasi-split
   (`quasiSplit_of_nilReg_soSub_nonempty`), hence split with a split family `w_{-k..k}` and
   `dim U = 2k + 1` (`exists_isSplitFamily_of_odd_of_quasiSplit`).
3. Non-splitting of `(adV Q Y).charpoly` implies `Y` is not `GSpin(Q)`-conjugate into
   `splitCartanSo Q w k` (`not_mem_splitCartanSo_conj_of_not_splits_charpoly`).
4. Conclude by `sum_regNil_orbitMeasure_fourier_soSub_eq_zero` (descent of `bp_eq_3_4_6_gspin`). -/
theorem sum_regNil_orbitMeasure_fourier_soSub_eq_zero_of_not_splits (ψ : NontrivialAddChar F)
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {Q : QuadraticForm F U} (hQ : IsNondeg Q) (hodd : Odd (finrank F U))
    (f : ↥(soSub Q) → ℂ) (hf : IsTestFn f)
    (hsupp : ∀ Y : ↥(soSub Q), f Y ≠ 0 →
      IsRegularSS (soSub Q) (Y : CliffordAlgebra Q) ∧
      ¬ (adV Q (Y : CliffordAlgebra Q)).charpoly.Splits) :
    ∑ᶠ O ∈ NilReg (GSpin Q) (soSub Q),
      ∫ X, fourierLie (soSub Q) (cliffTraceBilin Q) ψ f X
        ∂(orbitMeasure (GSpin Q) (soSub Q) (cliffTraceBilin Q) ψ O) = 0 := by
  by_cases hne : (NilReg (GSpin Q) (soSub Q)).Nonempty
  · have hqs : IsQuasiSplitQF Q := quasiSplit_of_nilReg_soSub_nonempty hQ hne
    obtain ⟨w, ν, k, hν, hw, hdim⟩ := exists_isSplitFamily_of_odd_of_quasiSplit hQ hodd hqs
    refine sum_regNil_orbitMeasure_fourier_soSub_eq_zero ψ hQ hν hw hdim f hf fun Y hYf => ?_
    obtain ⟨hreg, hns⟩ := hsupp Y hYf
    exact ⟨hreg, not_mem_splitCartanSo_conj_of_not_splits_charpoly hν hw hdim Y.property hns⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

end GSpinGGP
