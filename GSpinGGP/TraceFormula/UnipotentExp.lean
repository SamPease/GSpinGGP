/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LieScuspSteps
import GSpinGGP.Foundations.NilpotentConj
import GSpinGGP.Foundations.UnipotentHaar
import GSpinGGP.Foundations.OrthogonalExp
import GSpinGGP.GGP.FlagUnipExp

/-!
# The exponential `𝔲 → U(F)` of the unipotent radical of a parabolic subgroup of `G`

For a pair of isotropic flags with unipotent radical `U = N_{F_W} × N_{F_V} ⊆ G(F)` and Lie algebra
`𝔲 ⊆ 𝔤⁰` (Thesis §5.1.2):

* `log_mem_lieFlagUnip`, `exp_mem_flagUnip`: on one factor `exp` and `log` exchange `𝔫_F` and `N_F`
  (`GSpinGGP.GGP.FlagUnipExp`).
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

/-- **`log u ∈ 𝔫_F` for `u ∈ N_F`**: `log_mem_flagUnipLie`, as `lieFlagUnip Fl` is
`flagUnipLie Q Fl`. -/
theorem log_mem_lieFlagUnip {Fl : IsotropicFlag Q} {u : GSpin Q} (hu : u ∈ flagUnip Fl) :
    log (((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)) ∈ lieFlagUnip Fl :=
  log_mem_flagUnipLie hu

/-- **`e^X ∈ N_F` for `X ∈ 𝔫_F`** (`V` nondegenerate): `exists_exp_mem_flagUnip`, as
`lieFlagUnip Fl` is `flagUnipLie Q Fl`. -/
theorem exp_mem_flagUnip (hQ : IsNondeg Q) {Fl : IsotropicFlag Q} {X : CliffordAlgebra Q}
    (hX : X ∈ lieFlagUnip Fl) :
    ∃ hn : IsNilpotent X, ∃ hg : TauCeti.nilpotentExpUnit hn ∈ GSpin Q,
      (⟨_, hg⟩ : GSpin Q) ∈ flagUnip Fl :=
  exists_exp_mem_flagUnip hQ hX

end Factor

/-! ## 2. `G = GSpin(W) × GSpin(V)`: `exp : 𝔲 ≃ₜ U(F)` -/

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
