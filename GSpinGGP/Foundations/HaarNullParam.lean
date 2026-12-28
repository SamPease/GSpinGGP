/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.RegularAt
import TauCeti.MeasureTheory.Measure.Haar.ZeroLocus

/-!
# Haar-null sets detected by a parametrization

* `measure_eq_zero_of_forall_param`: let `μ` be a left-invariant measure on a group `G` and
  `φ : Y → G` a measurable map from a space with a nonzero measure `ν`. If for *every* `g ∈ G` the
  set `{y | g φ(y) ∈ Z}` is `ν`-null, then `Z` is `μ`-null. (Fubini on `G × Y`: for almost every
  `y` the translate `Z φ(y)⁻¹` is null.) No regularity of `φ` is used; in particular `φ` need not
  be a chart, nor surjective.
* `polyFun K σ`: the algebra of polynomial functions on `σ → K`.
* `measure_compl_eq_zero_of_mem_genericAt`: over a locally compact nondiscrete field, a set
  containing a nonempty principal Zariski-open subset of `σ → K` has null complement, for every
  σ-finite invariant measure (Tau Ceti's `MvPolynomial.measure_setOf_eval_eq_zero`).
-/

open MeasureTheory

namespace GSpinGGP

/-- **Null sets through a parametrization.** If `{y | g φ(y) ∈ Z}` is null for every `g ∈ G`,
then `Z` is null for the left-invariant measure `μ`. -/
theorem measure_eq_zero_of_forall_param {G Y : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
    [MeasurableSpace Y] (ν : Measure Y) [SFinite ν] [NeZero ν] {φ : Y → G} (hφ : Measurable φ)
    {Z : Set G} (hZ : MeasurableSet Z) (h : ∀ g : G, ν {y | g * φ y ∈ Z} = 0) : μ Z = 0 := by
  have hS : MeasurableSet {p : Y × G | p.2 * φ p.1 ∈ Z} :=
    (measurable_snd.mul (hφ.comp measurable_fst)) hZ
  have h0 : (ν.prod μ) {p : Y × G | p.2 * φ p.1 ∈ Z} = 0 := by
    rw [Measure.prod_apply_symm hS]
    simp only [Set.preimage_ofPred_eq, h, lintegral_zero]
  obtain ⟨y, hy⟩ := (Measure.measure_ae_null_of_prod_null h0).exists
  exact (measure_mul_right_null μ (φ y)).1 hy

section Polynomial

variable (K σ : Type*) [Field K]

/-- The algebra of polynomial functions on `σ → K`. -/
noncomputable def polyFun : Subalgebra K ((σ → K) → K) :=
  (MvPolynomial.aeval fun (i : σ) (x : σ → K) => x i).range

variable {K σ}

theorem aeval_coord_apply (P : MvPolynomial σ K) (x : σ → K) :
    MvPolynomial.aeval (fun (i : σ) (x : σ → K) => x i) P x = MvPolynomial.eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem coord_mem_polyFun (i : σ) : (fun x : σ → K => x i) ∈ polyFun K σ :=
  ⟨MvPolynomial.X i, by simp⟩

end Polynomial

/-- A set containing a nonempty principal Zariski-open subset of `σ → K` has null complement. -/
theorem measure_compl_eq_zero_of_mem_genericAt {K σ : Type*} [NontriviallyNormedField K]
    [LocallyCompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    [Finite σ] (ν : Measure (σ → K)) [SigmaFinite ν] [ν.IsAddLeftInvariant] {y₀ : σ → K}
    {S : Set (σ → K)} (hS : S ∈ genericAt (polyFun K σ) y₀) : ν Sᶜ = 0 := by
  obtain ⟨_, ⟨P, rfl⟩, h0, h⟩ := hS
  change MvPolynomial.aeval (fun (i : σ) (x : σ → K) => x i) P y₀ ≠ 0 at h0
  rw [aeval_coord_apply] at h0
  refine measure_mono_null (fun y hy => ?_) (MvPolynomial.measure_setOf_eval_eq_zero ν P
    fun hP => h0 (by rw [hP, map_zero]))
  by_contra hne
  refine hy (h y ?_)
  change MvPolynomial.aeval (fun (i : σ) (x : σ → K) => x i) P y ≠ 0
  rwa [aeval_coord_apply]

end GSpinGGP
