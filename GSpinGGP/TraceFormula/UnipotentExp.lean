/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieScuspSteps
import GSpinGGP.Foundations.NilpotentConj
import GSpinGGP.Foundations.UnipotentHaar
import GSpinGGP.Foundations.OrthogonalExp

/-!
# The exponential `𝔲 → U(F)` of the unipotent radical of a parabolic subgroup of `G`

For a pair of isotropic flags with unipotent radical `U = N_{F_W} × N_{F_V} ⊆ G(F)` and Lie algebra
`𝔲 ⊆ 𝔤⁰` (Thesis §5.1.2):

* `exp_mem_GSpin`: for nilpotent `X ∈ gspin(V)`, `e^X ∈ GSpin(V)` (conjugation by `e^X` is
  `e^{ad X}`, which preserves `ι(V)`).
* `log_mem_lieFlagUnip`: for `u ∈ N_F`, `log u ∈ 𝔫_F` (in particular `log u ∈ so(V) ⊆ C(V)`):
  `ad (log u) = log (conj u)` is a polynomial without constant term in `conj u − 1`, which
  preserves `ι(V)` and lowers the flag; `log u` is nilpotent, so `tr L_{log u} = 0`.
* `exp_mem_flagUnip`: for `X ∈ 𝔫_F`, `e^X ∈ N_F` (`X` has weight `≥ 1`).
* `GGPData.pow_finrank_eq_zero_of_mem_lieUnip`, `GGPData.sub_one_pow_finrank_eq_zero`: every
  `N ∈ 𝔲` and every `u − 1`, `u ∈ U(F)`, is killed by the power `dim (C(W) × C(V))`; on `𝔲`,
  `expA` is the finite exponential (`GGPData.expA_eq_exp_of_mem_lieUnip`).
* `GGPData.exists_homeomorph_lieUnip_parabolicU`: **`exp : 𝔲 → U(F)` is a homeomorphism**, with
  inverse the finite logarithm.
* `GGPData.isHaarMeasure_map_expHomeomorph`, `GGPData.exists_isAddHaarMeasure_lieUnip_eq_expA_image`:
  **`exp` carries additive Haar measure of `𝔲` to Haar measure of `U(F)`** and back.

These are the facts on `U(F)` used in Waldspurger 2010 §8.2 (the change of variables
`N ↦ e^{−X} e^{X+N}` between `𝔲(F)` and `U(F)`).
-/

noncomputable section

open MeasureTheory Topology CliffordAlgebra Module IsNilpotent

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. One factor: `GSpin(V)` -/

section Factor

variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V] {Q : QuadraticForm F V}
  [Module ℚ V] [IsScalarTower ℚ F V]

/-- Commutators with `X ∈ gspin(V)` preserve `ι(V)`. -/
theorem mul_sub_mul_mem_range_ι {X : CliffordAlgebra Q} (hX : X ∈ gspin Q) {s : CliffordAlgebra Q}
    (hs : s ∈ LinearMap.range (ι Q)) : X * s - s * X ∈ LinearMap.range (ι Q) := by
  obtain ⟨w, rfl⟩ := hs
  rw [← Ring.lie_def]
  exact hX.2 w

theorem exp_mem_even {X : CliffordAlgebra Q} (hX : X ∈ even Q) : exp X ∈ even Q :=
  exp_mem_subalgebra_of_mem _ hX

theorem log_mem_even {u : CliffordAlgebra Q} (hu : u ∈ even Q) : log u ∈ even Q :=
  log_mem_subalgebra_of_mem _ hu

/-- **`e^X ∈ GSpin(V)` for nilpotent `X ∈ gspin(V)`**: `e^X` is even, and conjugation by `e^{±X}`
is `e^{± ad X}`, which preserves `ι(V)` (`exp_mul_mul_exp_neg_sub_mem`). -/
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

/-- `x ∈ ι(Z)` for a subspace `Z` and `x = ι v` forces `v ∈ Z`. -/
theorem mem_of_ι_mem_map {Z : Submodule F V} {v : V} (h : ι Q v ∈ Z.map (ι Q)) : v ∈ Z := by
  obtain ⟨w, hw, he⟩ := h
  rwa [← ι_injective Q he]

/-- Conjugation by `u ∈ GSpin(V)` on `ι(V)` is `ι ∘ P(u)`. -/
theorem conj_ι_sub_mem_map {u : GSpin Q} {Z Z' : Submodule F V}
    (h : ∀ w ∈ Z, specP Q u w - w ∈ Z') {s : CliffordAlgebra Q} (hs : s ∈ Z.map (ι Q)) :
    ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * s *
      ((((u : (CliffordAlgebra Q)ˣ))⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) - s ∈
        Z'.map (ι Q) := by
  obtain ⟨w, hw, rfl⟩ := hs
  rw [← ι_specP, ← map_sub]
  exact Submodule.mem_map_of_mem (h w hw)

/-- **`log u ∈ 𝔫_F` for `u ∈ N_F`** (the logarithm of a unipotent element of `GSpin(V)` lies in the
Lie algebra of its unipotent radical, as an element of `so(V) ⊆ C(V)`). -/
theorem log_mem_lieFlagUnip {Fl : IsotropicFlag Q} {u : GSpin Q} (hu : u ∈ flagUnip Fl) :
    log (((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ∈ lieFlagUnip Fl := by
  obtain ⟨hstab, h1, h2, hnil⟩ := hu
  set a := ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  set L := log a
  have hLn : IsNilpotent L := isNilpotent_log hnil
  -- `[L, ·]` maps `ι(Z)` into `ι(Z')` when `P(u) − 1` maps `Z` into `Z'` and `Z'` into itself
  have hcomm : ∀ Z Z' : Submodule F V, (∀ w ∈ Z, specP Q u w - w ∈ Z') →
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
  refine mem_lieFlagUnip.2 ⟨⟨hgspin, htr⟩, fun i v hv => ?_, fun v hv => ?_⟩
  · apply mem_of_ι_mem_map (Q := Q)
    rw [ι_adV hgspin]
    exact hcomm _ _ (h1 i) (hstabZ _) v hv
  · apply mem_of_ι_mem_map (Q := Q)
    rw [ι_adV hgspin]
    exact hcomm _ _ h2 (hstabZ _) v hv

/-- **`e^X ∈ N_F` for `X ∈ 𝔫_F`** (`V` nondegenerate): `X` has weight `≥ 1`, hence is nilpotent,
`e^X ∈ GSpin(V)`, `e^X − 1` has weight `≥ 1` and `e^{−X}` weight `≥ 0`
(`mem_flagUnip_of_sub_one_mem_wtFil`). -/
theorem exp_mem_flagUnip (hQ : IsNondeg Q) {Fl : IsotropicFlag Q} {X : CliffordAlgebra Q}
    (hX : X ∈ lieFlagUnip Fl) :
    ∃ hn : IsNilpotent X, ∃ hg : TauCeti.nilpotentExpUnit hn ∈ GSpin Q,
      (⟨_, hg⟩ : GSpin Q) ∈ flagUnip Fl := by
  have hX1 := mem_wtFil_one_of_mem_lieFlagUnip hQ hX
  have hn := isNilpotent_of_mem_wtFil_one Fl.isWtFil hX1
  have hg := exp_mem_GSpin hX.1.1 hn
  refine ⟨hn, hg, mem_flagUnip_of_sub_one_mem_wtFil ?_ ?_⟩
  · simpa using exp_sub_one_mem_of_filtration (wtFil Q (flagWt Fl)) (fun _ _ h => wtFil_anti h)
      (fun _ _ _ _ hx hy => mul_mem_wtFil hx hy)
      (by simpa using algebraMap_mem_wtFil (Q := Q) (Vf := flagWt Fl) (1 : F) le_rfl) hX1 hn
  · have h := exp_sub_one_mem_of_filtration (wtFil Q (flagWt Fl)) (fun _ _ h => wtFil_anti h)
      (fun _ _ _ _ hx hy => mul_mem_wtFil hx hy)
      (by simpa using algebraMap_mem_wtFil (Q := Q) (Vf := flagWt Fl) (1 : F) le_rfl)
      (neg_mem hX1) hn.neg
    have h1 : (1 : CliffordAlgebra Q) ∈ wtFil Q (flagWt Fl) 0 := by
      simpa using algebraMap_mem_wtFil (Q := Q) (Vf := flagWt Fl) (1 : F) le_rfl
    simpa using add_mem (wtFil_anti (show (0 : ℤ) ≤ 1 by norm_num) h) h1

/-- The weight filtration of `C(V)` attached to a weight filtration of `V` with weights in
`[−N, N]` vanishes in weights `> N · dim V`. -/
theorem wtFil_eq_bot_of_isWtFil {Vf : ℤ → Submodule F V} {N : ℕ} (hV : IsWtFil Q Vf N) {j : ℤ}
    (hj : (N : ℤ) * finrank F V < j) : wtFil Q Vf j = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h := equivExterior_mem_wtFil hV hx
  rw [wtFil_exterior_eq_bot hV.bot hj, Submodule.mem_bot] at h
  rw [Submodule.mem_bot]
  exact (equivExterior Q).injective (by rw [h, map_zero])

end Factor

/-! ## 2. `G = GSpin(W) × GSpin(V)`: `exp : 𝔲 ≃ₜ U(F)` -/

/-- On nilpotent elements of a finite-dimensional algebra, `expA` is the finite exponential. -/
theorem expA_eq_exp_of_isNilpotent {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]
    [TopologicalSpace A] [IsModuleTopology F A] [Algebra ℚ A] {X : A} (hX : IsNilpotent X) :
    expA F X = exp X := by
  let _ := isTopologicalRing_of_moduleTopology F A
  exact normedSpace_exp_eq_exp hX

/-- Algebra maps commute with `expA` on nilpotent elements (no smallness needed). -/
theorem map_expA_of_isNilpotent {A B : Type*} [Ring A] [Algebra F A] [Module.Finite F A]
    [TopologicalSpace A] [IsModuleTopology F A] [Ring B] [Algebra F B] [Module.Finite F B]
    [TopologicalSpace B] [IsModuleTopology F B] (φ : A →ₐ[F] B) {N : A} (hN : IsNilpotent N) :
    φ (expA F N) = expA F (φ N) := by
  let _ : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ F)
  let _ : Algebra ℚ B := Algebra.compHom B (algebraMap ℚ F)
  rw [expA_eq_exp_of_isNilpotent hN, expA_eq_exp_of_isNilpotent (hN.map φ)]
  exact hN.map_exp φ.toRingHom

/-- `e^N` is unipotent for nilpotent `N`. -/
theorem isNilpotent_expA_sub_one {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]
    [TopologicalSpace A] [IsModuleTopology F A] {N : A} (hN : IsNilpotent N) :
    IsNilpotent (expA F N - 1) := by
  let _ : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ F)
  rw [expA_eq_exp_of_isNilpotent hN]
  exact IsNilpotent.isNilpotent_exp_sub_one hN

namespace GGPData

variable (d : GGPData F)

theorem isNilpotent_ambient_iff {x : d.ambient} :
    IsNilpotent x ↔ IsNilpotent x.1 ∧ IsNilpotent x.2 := by
  refine ⟨fun ⟨k, hk⟩ => ⟨⟨k, by simpa using congrArg Prod.fst hk⟩,
    ⟨k, by simpa using congrArg Prod.snd hk⟩⟩, fun ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ => ⟨k + l, ?_⟩⟩
  ext
  · simp [pow_eq_zero_of_le (by omega : k ≤ k + l) hk]
  · simp [pow_eq_zero_of_le (by omega : l ≤ k + l) hl]

theorem isNilpotent_of_mem_lieUnip {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {N : d.ambient} (hN : N ∈ d.lieUnip FW FV) : IsNilpotent N := by
  obtain ⟨h1, h2⟩ := d.fst_mem_wtFil_one_of_mem_lieUnip hN
  exact (d.isNilpotent_ambient_iff).2
    ⟨isNilpotent_of_mem_wtFil_one FW.isWtFil h1, isNilpotent_of_mem_wtFil_one FV.isWtFil h2⟩

/-- **Uniform nilpotency on `𝔲`**: `N^{dim (C(W) × C(V))} = 0`. -/
theorem pow_finrank_eq_zero_of_mem_lieUnip {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {N : d.ambient} (hN : N ∈ d.lieUnip FW FV) : N ^ finrank F d.ambient = 0 :=
  (isNilpotent_iff_pow_finrank N).1 (d.isNilpotent_of_mem_lieUnip hN)

/-- On `𝔲`, `expA` is the finite exponential: `e^N` is defined for every `N ∈ 𝔲`. -/
theorem expA_eq_exp_of_mem_lieUnip {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {N : d.ambient} (hN : N ∈ d.lieUnip FW FV) : expA F N = exp N :=
  expA_eq_exp_of_isNilpotent (d.isNilpotent_of_mem_lieUnip hN)

/-- The embedding `U(F) → (C(W) × C(V))ˣ`. -/
abbrev unipIncl (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    ↥(d.parabolicU FW FV) →* d.ambientˣ :=
  d.G.subtype.comp (d.parabolicU FW FV).subtype

theorem isEmbedding_unipIncl (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    IsEmbedding (d.unipIncl FW FV) :=
  IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

theorem isNilpotent_unipIncl_sub_one {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (u : ↥(d.parabolicU FW FV)) : IsNilpotent ((d.unipIncl FW FV u : d.ambient) - 1) :=
  (d.isNilpotent_ambient_iff).2 ⟨u.2.1.2.2.2, u.2.2.2.2.2⟩

/-- **Uniform unipotency on `U(F)`**: `(u − 1)^{dim (C(W) × C(V))} = 0`. -/
theorem sub_one_pow_finrank_eq_zero {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (u : ↥(d.parabolicU FW FV)) :
    ((d.unipIncl FW FV u : d.ambient) - 1) ^ finrank F d.ambient = 0 :=
  (isNilpotent_iff_pow_finrank _).1 (d.isNilpotent_unipIncl_sub_one u)

/-- **`e^N ∈ U(F)` for every `N ∈ 𝔲`.** -/
theorem exists_parabolicU_eq_exp {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {N : d.ambient} (hN : N ∈ d.lieUnip FW FV) :
    ∃ u : ↥(d.parabolicU FW FV), (d.unipIncl FW FV u : d.ambient) = exp N := by
  obtain ⟨-, h1, h2⟩ := hN
  obtain ⟨hn1, hg1, hu1⟩ := exp_mem_flagUnip d.nondeg h1
  obtain ⟨hn2, hg2, hu2⟩ := exp_mem_flagUnip d.nondeg_QV h2
  refine ⟨⟨d.pair (⟨_, hg1⟩, ⟨_, hg2⟩), hu1, hu2⟩, ?_⟩
  have hn : IsNilpotent N := (d.isNilpotent_ambient_iff).2 ⟨hn1, hn2⟩
  ext
  · change exp N.1 = (exp N).1
    exact (map_exp hn (RingHom.fst _ _)).symm
  · change exp N.2 = (exp N).2
    exact (map_exp hn (RingHom.snd _ _)).symm

/-- **`log u ∈ 𝔲` for every `u ∈ U(F)`.** -/
theorem log_mem_lieUnip {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (u : ↥(d.parabolicU FW FV)) : log (d.unipIncl FW FV u : d.ambient) ∈ d.lieUnip FW FV := by
  have hnil := d.isNilpotent_unipIncl_sub_one u
  have e1 : (log (d.unipIncl FW FV u : d.ambient)).1 =
      log (((d.fst u.1 : GSpin d.QW) : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) :=
    map_log hnil (RingHom.fst _ _)
  have e2 : (log (d.unipIncl FW FV u : d.ambient)).2 =
      log (((d.snd u.1 : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) :=
    map_log hnil (RingHom.snd _ _)
  have h1 := log_mem_lieFlagUnip u.2.1
  have h2 := log_mem_lieFlagUnip u.2.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change (log (d.unipIncl FW FV u : d.ambient)).1 ∈ soSub d.QW; rw [e1]; exact h1.1
  · change (log (d.unipIncl FW FV u : d.ambient)).2 ∈ soSub d.QV; rw [e2]; exact h2.1
  · change (log (d.unipIncl FW FV u : d.ambient)).1 ∈ lieFlagUnip FW; rw [e1]; exact h1
  · change (log (d.unipIncl FW FV u : d.ambient)).2 ∈ lieFlagUnip FV; rw [e2]; exact h2

/-- **`exp : 𝔲 → U(F)` is a homeomorphism** (Waldspurger 2010 §8.2), with inverse the finite
logarithm: `e N = e^N` and `e⁻¹ u = log u = Σ_{k ≥ 1} (−1)^{k+1} (u − 1)^k / k` (a finite sum). -/
theorem exists_homeomorph_lieUnip_parabolicU (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    ∃ e : ↥(d.lieUnip FW FV) ≃ₜ ↥(d.parabolicU FW FV),
      (∀ N, (d.unipIncl FW FV (e N) : d.ambient) = expA F (N : d.ambient)) ∧
      ∀ u, ((e.symm u : ↥(d.lieUnip FW FV)) : d.ambient) = log (d.unipIncl FW FV u : d.ambient) := by
  obtain ⟨e, he, he'⟩ := exists_homeomorph_exp_of_unipotent (d.lieUnip FW FV) (d.unipIncl FW FV)
    (d.isEmbedding_unipIncl FW FV) (fun N hN => d.pow_finrank_eq_zero_of_mem_lieUnip hN)
    (fun u => d.sub_one_pow_finrank_eq_zero u) (fun N hN => d.exists_parabolicU_eq_exp hN)
    (fun u => d.log_mem_lieUnip u)
  exact ⟨e, fun N => by rw [he, d.expA_eq_exp_of_mem_lieUnip N.2], he'⟩

/-! ## 3. Haar measures: `dN ↦ c · du` -/

/-- The weight filtration of `C(W) × C(V)` attached to a pair of flags is finite. -/
theorem exists_wtFilAmb_eq_bot (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    ∃ m : ℕ, d.wtFilAmb FW FV m = ⊥ := by
  refine ⟨FW.len * finrank F (Fin d.m → F) + FV.len * finrank F d.V + 1, ?_⟩
  rw [eq_bot_iff]
  rintro x ⟨h1, h2⟩
  have a0 : (0 : ℤ) ≤ (FW.len : ℤ) * finrank F (Fin d.m → F) := by positivity
  have b0 : (0 : ℤ) ≤ (FV.len : ℤ) * finrank F d.V := by positivity
  rw [SetLike.mem_coe, wtFil_eq_bot_of_isWtFil FW.isWtFil (by push_cast; omega),
    Submodule.mem_bot] at h1
  rw [SetLike.mem_coe, wtFil_eq_bot_of_isWtFil FV.isWtFil (by push_cast; omega),
    Submodule.mem_bot] at h2
  exact (Submodule.mem_bot F).2 (Prod.ext h1 h2)

instance instBorelSpaceLieUnip (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    BorelSpace ↥(d.lieUnip FW FV) := ⟨rfl⟩

/-- **`exp` carries additive Haar measure of `𝔲` to Haar measure of `U(F)`**: for the
homeomorphism `e : 𝔲 ≃ₜ U(F)`, `N ↦ e^N` (`exists_homeomorph_lieUnip_parabolicU`) and any additive
Haar measure `μ` on `𝔲`, `e_* μ` is a Haar measure on `U(F)`.  Left translation by `e^{N₀}` reads
`N ↦ log(e^{N₀} e^N)` on `𝔲`, which is triangular for the weight filtration
(`isHaarMeasure_map_of_unipotent`). -/
theorem isHaarMeasure_map_expHomeomorph {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (e : ↥(d.lieUnip FW FV) ≃ₜ ↥(d.parabolicU FW FV))
    (he : ∀ N, (d.unipIncl FW FV (e N) : d.ambient) = expA F (N : d.ambient))
    (he' : ∀ u, ((e.symm u : ↥(d.lieUnip FW FV)) : d.ambient) = log (d.unipIncl FW FV u : d.ambient))
    (μ : Measure ↥(d.lieUnip FW FV)) [μ.IsAddHaarMeasure] : (μ.map e).IsHaarMeasure := by
  obtain ⟨m, hm⟩ := d.exists_wtFilAmb_eq_bot FW FV
  exact isHaarMeasure_map_of_unipotent (d.lieUnip FW FV) (d.unipIncl FW FV)
    (fun N hN => d.pow_finrank_eq_zero_of_mem_lieUnip hN) (fun u => d.sub_one_pow_finrank_eq_zero u)
    e (fun N => by rw [he, d.expA_eq_exp_of_mem_lieUnip N.2]) he' (d.wtFilAmb FW FV)
    (d.wtFilAmb_anti FW FV) (d.mul_mem_wtFilAmb FW FV) (d.one_mem_wtFilAmb FW FV)
    (fun _ hN => d.fst_mem_wtFil_one_of_mem_lieUnip hN) m hm μ

/-- **`dN ↦ c · du`**: for the homeomorphism `e : 𝔲 ≃ₜ U(F)`, `N ↦ e^N`, an additive Haar measure
`μ` on `𝔲` and a Haar measure `μU` on `U(F)`, `e_* μ = c · μU` for some `c > 0` (uniqueness of
Haar measure, `isHaarMeasure_map_expHomeomorph`). -/
theorem exists_map_expHomeomorph_eq_smul {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    (e : ↥(d.lieUnip FW FV) ≃ₜ ↥(d.parabolicU FW FV))
    (he : ∀ N, (d.unipIncl FW FV (e N) : d.ambient) = expA F (N : d.ambient))
    (he' : ∀ u, ((e.symm u : ↥(d.lieUnip FW FV)) : d.ambient) = log (d.unipIncl FW FV u : d.ambient))
    (μ : Measure ↥(d.lieUnip FW FV)) [μ.IsAddHaarMeasure] (μU : Measure ↥(d.parabolicU FW FV))
    [μU.IsHaarMeasure] : ∃ c : NNReal, c ≠ 0 ∧ μ.map e = c • μU := by
  have hH := d.isHaarMeasure_map_expHomeomorph e he he' μ
  obtain ⟨-, -, -, h2, -⟩ := submodule_topology (d.lieUnip FW FV)
  have : SecondCountableTopology ↥(d.parabolicU FW FV) := e.symm.isEmbedding.secondCountableTopology
  exact ⟨_, (Measure.haarScalarFactor_pos_of_isHaarMeasure (μ.map e) μU).ne',
    Measure.isMulLeftInvariant_eq_smul (μ.map e) μU⟩

/-- **Haar measure of `U(F)` in exponential coordinates** (the form of the measure `μ𝔲` of
Waldspurger 2010 §1.2, "en inversant le procédé ci-dessus, on munit aussi `u(F)` d'une mesure"):
for every Haar measure `μU` on `U(F)` there is an additive Haar measure `μ𝔲` on `𝔲` with
`μ𝔲 S = μU {u | u = e^N for some N ∈ S}` for every measurable `S ⊆ 𝔲`. -/
theorem exists_isAddHaarMeasure_lieUnip_eq_expA_image (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    (μU : Measure ↥(d.parabolicU FW FV)) [μU.IsHaarMeasure] :
    ∃ μ𝔲 : Measure ↥(d.lieUnip FW FV), μ𝔲.IsAddHaarMeasure ∧
      ∀ S : Set ↥(d.lieUnip FW FV), MeasurableSet S →
        μ𝔲 S = μU {u | ∃ N ∈ S, (d.unipIncl FW FV u : d.ambient) = expA F (N : d.ambient)} := by
  obtain ⟨e, he, he'⟩ := d.exists_homeomorph_lieUnip_parabolicU FW FV
  obtain ⟨h1, -, -, h2, -⟩ := submodule_topology (d.lieUnip FW FV)
  have : SecondCountableTopology ↥(d.parabolicU FW FV) := e.symm.isEmbedding.secondCountableTopology
  obtain ⟨m, hm⟩ := d.exists_wtFilAmb_eq_bot FW FV
  refine ⟨μU.map e.symm, isAddHaarMeasure_map_symm_of_unipotent (d.lieUnip FW FV)
    (d.unipIncl FW FV) (fun N hN => d.pow_finrank_eq_zero_of_mem_lieUnip hN)
    (fun u => d.sub_one_pow_finrank_eq_zero u)
    e (fun N => by rw [he, d.expA_eq_exp_of_mem_lieUnip N.2]) he' (d.wtFilAmb FW FV)
    (d.wtFilAmb_anti FW FV) (d.mul_mem_wtFilAmb FW FV) (d.one_mem_wtFilAmb FW FV)
    (fun _ hN => d.fst_mem_wtFil_one_of_mem_lieUnip hN) m hm μU, fun S hS => ?_⟩
  rw [Measure.map_apply e.symm.continuous.measurable hS]
  congr 1
  ext u
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine ⟨fun h => ⟨_, h, by rw [← he, Homeomorph.apply_symm_apply]⟩, ?_⟩
  rintro ⟨N, hN, hu⟩
  have : u = e N := (d.isEmbedding_unipIncl FW FV).injective (Units.ext (by rw [hu, he]))
  rwa [this, Homeomorph.symm_apply_apply]

end GGPData

end GSpinGGP
