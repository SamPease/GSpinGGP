/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.LocalGroups
import GSpinGGP.Foundations.NilpotentConj
import GSpinGGP.Foundations.OrthogonalExp
import GSpinGGP.Foundations.UnipotentHaar
import GSpinGGP.GGP.ContractionWeight
import GSpinGGP.GGP.ParabolicLie

/-!
# The exponential of the unipotent radical `N_F ⊆ GSpin(V)` of an isotropic flag

For an isotropic flag `F` of a nondegenerate quadratic space `V` with unipotent radical
`N_F = flagUnip F` and Lie algebra `𝔫_F = flagUnipLie Q F`:

* `exp_mem_GSpin`: for nilpotent `X ∈ gspin(V)`, `e^X ∈ GSpin(V)` (conjugation by `e^X` is
  `e^{ad X}`, which preserves `ι(V)`).
* `log_mem_flagUnipLie`: for `u ∈ N_F`, `log u ∈ 𝔫_F` (in particular `log u ∈ so(V) ⊆ C(V)`):
  `ad (log u) = log (conj u)` is a polynomial without constant term in `conj u − 1`, which
  preserves `ι(V)` and lowers the flag; `log u` is nilpotent, so `tr L_{log u} = 0`.
* `exists_exp_mem_flagUnip`: for `X ∈ 𝔫_F`, `e^X ∈ N_F` (`X` has weight `≥ 1`).
* `exists_homeomorph_flagUnipLie_flagUnip`: over a local field, `exp : 𝔫_F → N_F` is a
  homeomorphism carrying additive Haar measures to Haar measures.

The first three hold over every field of characteristic zero, the last over every local field: so in
the non-archimedean, real and complex cases alike.
-/

noncomputable section

open MeasureTheory Topology CliffordAlgebra Module IsNilpotent

namespace GSpinGGP

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Algebra

variable {K : Type*} [Field K] [CharZero K] [Invertible (2 : K)]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V] {Q : QuadraticForm K V}
  [Module ℚ V] [IsScalarTower ℚ K V]

omit [CharZero K] [Invertible (2 : K)] [Module.Finite K V] [Module ℚ V] [IsScalarTower ℚ K V] in
/-- Commutators with `X ∈ gspin(V)` preserve `ι(V)`. -/
theorem mul_sub_mul_mem_range_ι {X : CliffordAlgebra Q} (hX : X ∈ gspin Q) {s : CliffordAlgebra Q}
    (hs : s ∈ LinearMap.range (ι Q)) : X * s - s * X ∈ LinearMap.range (ι Q) := by
  obtain ⟨w, rfl⟩ := hs
  rw [← Ring.lie_def]
  exact hX.2 w

omit [Invertible (2 : K)] [Module.Finite K V] in
theorem exp_mem_even {X : CliffordAlgebra Q} (hX : X ∈ even Q) : exp X ∈ even Q :=
  exp_mem_subalgebra_of_mem _ hX

omit [Invertible (2 : K)] [Module.Finite K V] in
theorem log_mem_even {u : CliffordAlgebra Q} (hu : u ∈ even Q) : log u ∈ even Q :=
  log_mem_subalgebra_of_mem _ hu

omit [Invertible (2 : K)] [Module.Finite K V] in
/-- **`e^X ∈ GSpin(V)` for nilpotent `X ∈ gspin(V)`**: `e^X` is even, and conjugation by `e^{±X}`
is `e^{± ad X}`, which preserves `ι(V)` (`exp_mul_mul_exp_neg_sub_mem`).
Unified: any field of characteristic zero. -/
theorem exp_mem_GSpin {X : CliffordAlgebra Q} (hX : X ∈ gspin Q) (hn : IsNilpotent X) :
    TauCeti.nilpotentExpUnit hn ∈ GSpin Q := by
  have key : ∀ Y ∈ gspin Q, ∀ hY : IsNilpotent Y, ∀ v,
      exp Y * ι Q v * exp (-Y) ∈ LinearMap.range (ι Q) := fun Y hY hYn v => by
    have h := exp_mul_mul_exp_neg_sub_mem (S := LinearMap.range (ι Q))
      (S' := LinearMap.range (ι Q)) hYn (fun s hs => mul_sub_mul_mem_range_ι hY hs)
      (fun s hs => mul_sub_mul_mem_range_ι hY hs) (LinearMap.mem_range_self _ v)
    simpa using add_mem h (LinearMap.mem_range_self (ι Q) v)
  refine ⟨exp_mem_even hX.1, fun v => ?_, fun v => ?_⟩
  · simpa using key X hX hn v
  · simpa using key (-X) ((gspin Q).neg_mem hX) hn.neg v

omit [CharZero K] [Module.Finite K V] [Module ℚ V] [IsScalarTower ℚ K V] in
/-- `x ∈ ι(Z)` for a subspace `Z` and `x = ι v` forces `v ∈ Z`. -/
theorem mem_of_ι_mem_map {Z : Submodule K V} {v : V} (h : ι Q v ∈ Z.map (ι Q)) : v ∈ Z := by
  obtain ⟨w, hw, he⟩ := h
  rwa [← ι_injective Q he]

omit [CharZero K] [Module.Finite K V] [Module ℚ V] [IsScalarTower ℚ K V] in
/-- Conjugation by `u ∈ GSpin(V)` on `ι(V)` is `ι ∘ P(u)`. -/
theorem conj_ι_sub_mem_map {u : GSpin Q} {Z Z' : Submodule K V}
    (h : ∀ w ∈ Z, specP Q u w - w ∈ Z') {s : CliffordAlgebra Q} (hs : s ∈ Z.map (ι Q)) :
    ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * s *
      ((((u : (CliffordAlgebra Q)ˣ))⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - s ∈
        Z'.map (ι Q) := by
  obtain ⟨w, hw, rfl⟩ := hs
  rw [← ι_specP, ← map_sub]
  exact Submodule.mem_map_of_mem (h w hw)

/-- **`log u ∈ 𝔫_F` for `u ∈ N_F`** (the logarithm of a unipotent element of `GSpin(V)` lies in the
Lie algebra of its unipotent radical, as an element of `so(V) ⊆ C(V)`).
Unified: any field of characteristic zero. -/
theorem log_mem_flagUnipLie {Fl : IsotropicFlag Q} {u : GSpin Q} (hu : u ∈ flagUnip Fl) :
    log (((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ∈ flagUnipLie Q Fl := by
  obtain ⟨hstab, h1, h2, hnil⟩ := hu
  set a := ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  set L := log a
  have hLn : IsNilpotent L := isNilpotent_log hnil
  -- `[L, ·]` maps `ι(Z)` into `ι(Z')` when `P(u) − 1` maps `Z` into `Z'` and `Z'` into itself
  have hcomm : ∀ Z Z' : Submodule K V, (∀ w ∈ Z, specP Q u w - w ∈ Z') →
      (∀ w ∈ Z', specP Q u w - w ∈ Z') → ∀ v ∈ Z, L * ι Q v - ι Q v * L ∈ Z'.map (ι Q) :=
    fun Z Z' hZ hZ' v hv =>
      log_mul_sub_mul_log_mem (u := (u : (CliffordAlgebra Q)ˣ)) hnil
        (fun s hs => conj_ι_sub_mem_map hZ hs) (fun s hs => conj_ι_sub_mem_map hZ' hs)
        (Submodule.mem_map_of_mem hv)
  have hgspin : L ∈ gspin Q := by
    refine ⟨log_mem_even (mem_evenOdd_zero_of_mem_GSpin u), fun v => ?_⟩
    have h := hcomm ⊤ ⊤ (fun _ _ => trivial) (fun _ _ => trivial) v trivial
    rw [Submodule.map_top] at h
    rwa [Ring.lie_def]
  have htr : cliffTrace Q L = 0 := by
    refine IsNilpotent.eq_zero (LinearMap.isNilpotent_trace_of_isNilpotent ?_)
    obtain ⟨k, hk⟩ := hLn
    exact ⟨k, by rw [LinearMap.pow_mulLeft, hk]; ext; simp⟩
  have hstabZ : ∀ i, ∀ w ∈ Fl.sub i, specP Q u w - w ∈ Fl.sub i := fun i w hw =>
    sub_mem (flagStab_mapsTo hstab i hw) hw
  refine mem_flagUnipLie_iff_sub.2 ⟨⟨hgspin, htr⟩, fun i v hv => ?_, fun v hv => ?_⟩
  · apply mem_of_ι_mem_map (Q := Q)
    rw [ι_adV hgspin]
    exact hcomm _ _ (h1 i) (hstabZ _) v hv
  · apply mem_of_ι_mem_map (Q := Q)
    rw [ι_adV hgspin]
    exact hcomm _ _ h2 (hstabZ _) v hv

/-- **`e^X ∈ N_F` for `X ∈ 𝔫_F`** (`V` nondegenerate): `X` has weight `≥ 1`, hence is nilpotent,
`e^X ∈ GSpin(V)`, `e^X − 1` has weight `≥ 1` and `e^{−X}` weight `≥ 0`
(`mem_flagUnip_of_sub_one_mem_wtFil`).
Unified: any field of characteristic zero. -/
theorem exists_exp_mem_flagUnip (hQ : IsNondeg Q) {Fl : IsotropicFlag Q} {X : CliffordAlgebra Q}
    (hX : X ∈ flagUnipLie Q Fl) :
    ∃ hn : IsNilpotent X, ∃ hg : TauCeti.nilpotentExpUnit hn ∈ GSpin Q,
      (⟨_, hg⟩ : GSpin Q) ∈ flagUnip Fl := by
  have hX1 := mem_wtFil_one_of_mem_flagUnipLie hQ hX
  have hn := isNilpotent_of_mem_wtFil_one Fl.isWtFil hX1
  have hg := exp_mem_GSpin hX.1.1 hn
  refine ⟨hn, hg, mem_flagUnip_of_sub_one_mem_wtFil ?_ ?_⟩
  · simpa using exp_sub_one_mem_of_filtration (wtFil Q (flagWt Fl)) (fun _ _ h => wtFil_anti h)
      (fun _ _ _ _ hx hy => mul_mem_wtFil hx hy)
      (by simpa using algebraMap_mem_wtFil (Q := Q) (Vf := flagWt Fl) (1 : K) le_rfl) hX1 hn
  · have h := exp_sub_one_mem_of_filtration (wtFil Q (flagWt Fl)) (fun _ _ h => wtFil_anti h)
      (fun _ _ _ _ hx hy => mul_mem_wtFil hx hy)
      (by simpa using algebraMap_mem_wtFil (Q := Q) (Vf := flagWt Fl) (1 : K) le_rfl)
      (neg_mem hX1) hn.neg
    have h1 : (1 : CliffordAlgebra Q) ∈ wtFil Q (flagWt Fl) 0 := by
      simpa using algebraMap_mem_wtFil (Q := Q) (Vf := flagWt Fl) (1 : K) le_rfl
    simpa using add_mem (wtFil_anti (show (0 : ℤ) ≤ 1 by norm_num) h) h1

omit [CharZero K] [Module ℚ V] [IsScalarTower ℚ K V] in
/-- The weight filtration of `C(V)` attached to a weight filtration of `V` with weights in
`[−N, N]` vanishes in weights `> N · dim V`. -/
theorem wtFil_eq_bot_of_isWtFil {Vf : ℤ → Submodule K V} {N : ℕ} (hV : IsWtFil Q Vf N) {j : ℤ}
    (hj : (N : ℤ) * finrank K V < j) : wtFil Q Vf j = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h := equivExterior_mem_wtFil hV hx
  rw [wtFil_exterior_eq_bot hV.bot hj, Submodule.mem_bot] at h
  rw [Submodule.mem_bot]
  exact (equivExterior Q).injective (by rw [h, map_zero])

end Algebra

section LocalField

variable {F : Type*} [NontriviallyNormedField F] [LocalField F]
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V}
  [Module ℚ V] [IsScalarTower ℚ F V]

/-- **`exp : 𝔫_F → N_F` is a homeomorphism, with inverse the finite logarithm, and carries additive
Haar measures to Haar measures.**  Left translation in exponential coordinates is triangular for
the weight filtration of `C(V)` (`isHaarMeasure_map_of_unipotent`).  Unified: every local field. -/
theorem exists_homeomorph_flagUnipLie_flagUnip (hQ : IsNondeg Q) (Fl : IsotropicFlag Q)
    [MeasurableSpace ↥(flagUnipLie Q Fl).toSubmodule]
    [BorelSpace ↥(flagUnipLie Q Fl).toSubmodule]
    [MeasurableSpace ↥(flagUnip Fl)] [BorelSpace ↥(flagUnip Fl)] :
    ∃ e : ↥(flagUnipLie Q Fl).toSubmodule ≃ₜ ↥(flagUnip Fl),
      (∀ N, (((e N : GSpin Q) : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
        exp (N : CliffordAlgebra Q)) ∧
      ∀ μ : Measure ↥(flagUnipLie Q Fl).toSubmodule, μ.IsAddHaarMeasure →
        (μ.map e).IsHaarMeasure := by
  have : IsTopologicalRing (CliffordAlgebra Q) := isTopologicalRing_of_moduleTopology F _
  have : T2Space (CliffordAlgebra Q) := t2Space_of_moduleTopology F _
  have : ContinuousSMul F (CliffordAlgebra Q) := IsModuleTopology.toContinuousSMul F _
  have : IsTopologicalGroup (GSpin Q) := subgroup_isTopologicalGroup F _ _
  let j : ↥(flagUnip Fl) →* (CliffordAlgebra Q)ˣ := (GSpin Q).subtype.comp (flagUnip Fl).subtype
  have hn : ∀ N ∈ (flagUnipLie Q Fl).toSubmodule, N ^ finrank F (CliffordAlgebra Q) = 0 :=
    fun N hN => (isNilpotent_iff_pow_finrank N).1
      (isNilpotent_of_mem_wtFil_one Fl.isWtFil (mem_wtFil_one_of_mem_flagUnipLie hQ hN))
  have hU : ∀ u, ((j u : CliffordAlgebra Q) - 1) ^ finrank F (CliffordAlgebra Q) = 0 :=
    fun u => (isNilpotent_iff_pow_finrank _).1 u.2.2.2.2
  obtain ⟨e, he, he'⟩ := exists_homeomorph_exp_of_unipotent (flagUnipLie Q Fl).toSubmodule j
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) hn hU
    (fun N hN => by
      obtain ⟨h1, h2, h3⟩ := exists_exp_mem_flagUnip hQ hN
      exact ⟨⟨_, h3⟩, rfl⟩)
    fun u => log_mem_flagUnipLie u.2
  refine ⟨e, he, fun μ _ => isHaarMeasure_map_of_unipotent _ j hn hU e he he'
    (wtFil Q (flagWt Fl)) (fun _ _ h => wtFil_anti h) (fun _ _ _ _ hx hy => mul_mem_wtFil hx hy)
    (by simpa using algebraMap_mem_wtFil (Q := Q) (Vf := flagWt Fl) (1 : F) le_rfl)
    (fun _ hN => mem_wtFil_one_of_mem_flagUnipLie hQ hN) (Fl.len * finrank F V + 1)
    (wtFil_eq_bot_of_isWtFil Fl.isWtFil (by push_cast; omega)) μ⟩

end LocalField

end GSpinGGP
