/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.SquareIntegrable
import GSpinGGP.Foundations.RegularRestriction
import GSpinGGP.Foundations.CentralQuotientIntegrable
import GSpinGGP.Foundations.WeilUnfolding
import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.Irreducible
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Square-integrable representations modulo a split centre are weakly contained in `leftRegular`

Let `M` be a unimodular, locally compact, Hausdorff, second-countable topological group, `A ≤ M` a
closed normal subgroup, and `H : M →* Multiplicative E` a homomorphism into a finite-dimensional
real normed space `E` (continuous on `Multiplicative.toAdd ∘ H`) such that `ker(H|_A)` is compact
open in `A` and `H(A)` is a discrete cocompact `ℤ`-lattice in `E`.  Then every unitary
representation `ω` of `M` that is square-integrable modulo `A` (`IsSquareIntegrableMod A ω`) is
weakly contained in the left regular representation `leftRegular M`
(`IsSquareIntegrableMod.weaklyContainedIn_leftRegular`).

Proof:
1. Unimodularity of `A` and `M ⧸ A` and a Weil measure on `M ⧸ A` follow from unimodularity of `M`
   and `M`-invariance of the compact open subgroup `ker(H|_A)`
   (`unimodular_of_invariant_compactOpen`, `exists_isWeilMeasure_normal_quotient`).
2. Schur orthogonality modulo `A` (Tau Ceti's
   `ContRepresentation.IsTopologicallyIrreducible.exists_lintegral_normCoeffMod_sq_eq`, using
   `TauCeti.polishSpace_of_weaklyLocallyCompactSpace` and `QuotientGroup.borelSpace`) and the
   complex polarization identity (`inner_eq_sum_norm_sq_div_four`) give
   `∫_{M/A} conj(⟪ω(g⁻¹ x) v, v⟫) ⟪ω(x) v, v⟫ d(xA) = (‖v‖² / d₀) ⟪ω(g) v, v⟫`.
3. Weil's quotient formula (`lintegral_eq_lintegral_normal_quotient`,
   `IsWeilMeasure.integrable_fibre_and_integral_eq`) lets us cut off `x ↦ ⟪ω(x) v, v⟫` along the
   `ℓ^∞`-boxes `B_N` of a `ℤ`-basis of the lattice `H(A) ⊆ E`: the resulting functions
   `Ψ_N ∈ L²(M)` have diagonal coefficients converging uniformly on every compact subset of `M`
   to `g ↦ ⟪ω(g) v, v⟫`.

**Three cases.**  No local field appears in the signature, but the hypotheses on `H|_A` (compact
open kernel and discrete `ℤ`-lattice image) are the non-archimedean form of a split centre
`A_M(F)`.  Over `ℝ` and `ℂ` the map `H` carries `A_M(F)` onto `E`: its kernel on `A` is compact but
not open, and `H(A) = E` is not a lattice, so these hypotheses do not hold there.  The archimedean
counterpart is the same conclusion for a closed central subgroup `A` with `H|_A` proper and
`H(A) = E`, proved by the same cutoff argument using box volumes on `E` in place of lattice
counting.
-/

open MeasureTheory Topology Filter Module
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace GSpinGGP

/-! ## 1. Polarization of Schur orthogonality modulo `A` -/

section SchurPolarization

variable {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M]

omit [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M] in
/-- For a strongly continuous unitary representation `ω` with unitary central character on `A`,
`x ↦ conj(⟪ω(x) v, u₁⟫) * ⟪ω(x) v, u₂⟫` is right `A`-invariant. -/
private theorem coeff_mul_invariant {A : Subgroup M} [A.Normal] {ω : UnitaryRep M}
    (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A) (v u₁ u₂ : ω.H) (x : M)
    {a : M} (ha : a ∈ A) :
    conj ⟪ω.ρ (x * a) v, u₁⟫_ℂ * ⟪ω.ρ (x * a) v, u₂⟫_ℂ =
      conj ⟪ω.ρ x v, u₁⟫_ℂ * ⟪ω.ρ x v, u₂⟫_ℂ := by
  obtain ⟨ψ, hψ⟩ := hχ
  have hact : ∀ w : ω.H, ⟪ω.ρ (x * a) v, w⟫_ℂ = conj (ψ ⟨a, ha⟩ : ℂ) * ⟪ω.ρ x v, w⟫_ℂ := fun w => by
    have ha' : ω.ρ a v = (ψ ⟨a, ha⟩ : ℂ) • v := hψ ⟨a, ha⟩ v
    have hmul : ω.ρ (x * a) v = ω.ρ x (ω.ρ a v) := by rw [map_mul]; rfl
    rw [hmul, ha', map_smul, inner_smul_left]
  rw [hact u₁, hact u₂, map_mul, starRingEnd_self_apply]
  have hzz : (ψ ⟨a, ha⟩ : ℂ) * conj (ψ ⟨a, ha⟩ : ℂ) = 1 := (ψ ⟨a, ha⟩).property.2
  linear_combination (conj ⟪ω.ρ x v, u₁⟫_ℂ * ⟪ω.ρ x v, u₂⟫_ℂ) * hzz

/-- The `A`-invariant product `q ↦ conj(⟪ω(out q) v, u₁⟫) * ⟪ω(out q) v, u₂⟫` on `M ⧸ A`. -/
private def prodCoeffMod {A : Subgroup M} [A.Normal] {ω : UnitaryRep M} (v u₁ u₂ : ω.H)
    (q : M ⧸ A) : ℂ :=
  conj ⟪ω.ρ (Quotient.out q) v, u₁⟫_ℂ * ⟪ω.ρ (Quotient.out q) v, u₂⟫_ℂ

omit [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M] in
private theorem prodCoeffMod_mk {A : Subgroup M} [A.Normal] {ω : UnitaryRep M}
    (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A) (v u₁ u₂ : ω.H) (x : M) :
    prodCoeffMod (A := A) v u₁ u₂ (QuotientGroup.mk x) =
      conj ⟪ω.ρ x v, u₁⟫_ℂ * ⟪ω.ρ x v, u₂⟫_ℂ :=
  comp_out_mk_of_invariant A (f := fun g => conj ⟪ω.ρ g v, u₁⟫_ℂ * ⟪ω.ρ g v, u₂⟫_ℂ)
    (fun g _ ha => coeff_mul_invariant hχ v u₁ u₂ g ha) x

omit [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M] in
private theorem continuous_prodCoeffMod {A : Subgroup M} [A.Normal] {ω : UnitaryRep M}
    (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A) (v u₁ u₂ : ω.H) :
    Continuous (prodCoeffMod (A := A) v u₁ u₂) :=
  continuous_comp_out_of_invariant A
    (((ω.strongCont v).inner continuous_const).conj.mul ((ω.strongCont v).inner continuous_const))
    (fun g _ ha => coeff_mul_invariant hχ v u₁ u₂ g ha)

omit [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M] in
private theorem norm_prodCoeffMod_eq {A : Subgroup M} [A.Normal] {ω : UnitaryRep M}
    (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A) (v u₁ u₂ : ω.H) (q : M ⧸ A) :
    ‖prodCoeffMod (A := A) v u₁ u₂ q‖ = hχ.normCoeffMod v u₁ q * hχ.normCoeffMod v u₂ q := by
  induction q using QuotientGroup.induction_on with | H x =>
  rw [prodCoeffMod_mk hχ, norm_mul, RCLike.norm_conj, hχ.normCoeffMod_mk, hχ.normCoeffMod_mk]
  rfl

omit [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M] in
private theorem integrable_prodCoeffMod {A : Subgroup M} [A.Normal]
    [MeasurableSpace (M ⧸ A)] [BorelSpace (M ⧸ A)] {μ : Measure (M ⧸ A)} {ω : UnitaryRep M}
    (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A)
    (hL : ∀ u w : ω.H, MemLp (hχ.normCoeffMod u w) 2 μ) (v u₁ u₂ : ω.H) :
    Integrable (prodCoeffMod (A := A) v u₁ u₂) μ := by
  refine ((hL v u₁).integrable_mul (hL v u₂)).mono'
    (continuous_prodCoeffMod hχ v u₁ u₂).aestronglyMeasurable
    (Eventually.of_forall fun q => (norm_prodCoeffMod_eq hχ v u₁ u₂ q).le)

/-- Schur orthogonality modulo `A`, for the Borel `σ`-algebra on `M ⧸ A` (using Polishness of
`M` and `QuotientGroup.borelSpace`). -/
private theorem exists_schur_mod_center {A : Subgroup M} [A.Normal] (hA : IsClosed (A : Set M))
    [mQ : MeasurableSpace (M ⧸ A)] [hQ : BorelSpace (M ⧸ A)]
    [(Measure.haar : Measure (M ⧸ A)).IsMulRightInvariant] {ω : UnitaryRep M}
    (hω : IsSquareIntegrableMod A ω) {v : ω.H} (hv : v ≠ 0) :
    ∃ (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A) (d₀ : ℝ), 0 < d₀ ∧
      (∀ u w : ω.H, MemLp (hχ.normCoeffMod u w) 2 (Measure.haar : Measure (M ⧸ A))) ∧
      ∀ u w : ω.H, ∫⁻ q : M ⧸ A, ‖hχ.normCoeffMod u w q‖ₑ ^ 2 ∂Measure.haar =
        ENNReal.ofReal (‖u‖ ^ 2 * ‖w‖ ^ 2 / d₀) := by
  obtain ⟨hirr, hχ, hL⟩ := isSquareIntegrableMod_iff_memLp.1 hω
  have : IsClosed (A : Set M) := hA
  borelize M
  have := TauCeti.polishSpace_of_weaklyLocallyCompactSpace M
  have : SecondCountableTopology (M ⧸ A) :=
    TopologicalSpace.Quotient.secondCountableTopology QuotientGroup.isOpenMap_coe
  obtain rfl : mQ = QuotientGroup.measurableSpace A :=
    hQ.measurable_eq.trans (QuotientGroup.borelSpace (N := A)).measurable_eq.symm
  have : (Measure.haar : Measure (M ⧸ A)).IsInvInvariant :=
    Measure.isInvInvariant_of_isMulRightInvariant _
  obtain ⟨d₀, hd₀, h⟩ :=
    ((ContRepresentation.isTopologicallyIrreducible_iff_forall_closed_invariant
      ω.toContRepresentation).2 hirr).exists_lintegral_normCoeffMod_sq_eq
      ω.isUnitary ω.strongCont hχ hv hv (hL v v)
  exact ⟨hχ, d₀, hd₀, hL, h⟩

omit [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M] in
/-- Real diagonal integral `∫_{M/A} (normCoeffMod v u q)^2 = ‖v‖^2 ‖u‖^2 / d₀` from the
`lintegral` Schur identity. -/
private theorem integral_normCoeffMod_sq_eq {A : Subgroup M} [A.Normal]
    [MeasurableSpace (M ⧸ A)] {μ : Measure (M ⧸ A)} {ω : UnitaryRep M}
    (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A) {d₀ : ℝ} (hd₀ : 0 < d₀)
    {v u : ω.H} (hLvu : MemLp (hχ.normCoeffMod v u) 2 μ)
    (hschur : ∫⁻ q : M ⧸ A, ‖hχ.normCoeffMod v u q‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (‖v‖ ^ 2 * ‖u‖ ^ 2 / d₀)) :
    ∫ q : M ⧸ A, hχ.normCoeffMod v u q ^ 2 ∂μ = ‖v‖ ^ 2 * ‖u‖ ^ 2 / d₀ := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
    hLvu.integrable_sq.aestronglyMeasurable]
  have h (q : M ⧸ A) : ENNReal.ofReal (hχ.normCoeffMod v u q ^ 2) =
      ‖hχ.normCoeffMod v u q‖ₑ ^ 2 := by
    rw [Real.eNorm_eq_ofReal (hχ.normCoeffMod_nonneg v u q),
      ENNReal.ofReal_pow (hχ.normCoeffMod_nonneg v u q)]
  rw [lintegral_congr h, hschur, ENNReal.toReal_ofReal (by positivity)]

/-- **Polarized Schur orthogonality modulo `A`** (returning both the polarized integral and the
real diagonal integral): for `ω` square-integrable modulo `A` (with `M ⧸ A` unimodular) and
`v ≠ 0`, there is `d₀ > 0` such that
`∫_{M/A} conj(⟪ω(x) v, u₁⟫) ⟪ω(x) v, u₂⟫ d(xA) = (‖v‖² / d₀) ⟪u₁, u₂⟫`. -/
private theorem exists_integral_prodCoeffMod_eq {A : Subgroup M} [A.Normal]
    (hA : IsClosed (A : Set M)) [MeasurableSpace (M ⧸ A)] [BorelSpace (M ⧸ A)]
    [(Measure.haar : Measure (M ⧸ A)).IsMulRightInvariant]
    {ω : UnitaryRep M} (hω : IsSquareIntegrableMod A ω) {v : ω.H} (hv : v ≠ 0) :
    ∃ (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A) (d₀ : ℝ), 0 < d₀ ∧
      (∀ u w : ω.H, MemLp (hχ.normCoeffMod u w) 2 (Measure.haar : Measure (M ⧸ A))) ∧
      (∀ u : ω.H, ∫ q : M ⧸ A, hχ.normCoeffMod v u q ^ 2 ∂Measure.haar =
        ‖v‖ ^ 2 * ‖u‖ ^ 2 / d₀) ∧
      ∀ u₁ u₂ : ω.H,
        ∫ q : M ⧸ A, prodCoeffMod (A := A) v u₁ u₂ q ∂Measure.haar =
          ((‖v‖ ^ 2 / d₀ : ℝ) : ℂ) * ⟪u₁, u₂⟫_ℂ := by
  obtain ⟨hχ, d₀, hd₀, hL, hschur⟩ := exists_schur_mod_center hA hω hv
  have hdiagR (u : ω.H) : ∫ q : M ⧸ A, hχ.normCoeffMod v u q ^ 2 ∂Measure.haar =
      ‖v‖ ^ 2 * ‖u‖ ^ 2 / d₀ :=
    integral_normCoeffMod_sq_eq hχ hd₀ (hL v u) (hschur v u)
  refine ⟨hχ, d₀, hd₀, hL, hdiagR, fun u₁ u₂ => ?_⟩
  have hint (u : ω.H) : Integrable (fun q => ((hχ.normCoeffMod v u q ^ 2 : ℝ) : ℂ))
      (Measure.haar : Measure (M ⧸ A)) := (hL v u).integrable_sq.ofReal
  have hdiag (u : ω.H) : ∫ q : M ⧸ A, ((hχ.normCoeffMod v u q ^ 2 : ℝ) : ℂ) ∂Measure.haar =
      ((‖v‖ ^ 2 / d₀ : ℝ) : ℂ) * (‖u‖ : ℂ) ^ 2 := by
    rw [integral_complex_ofReal, hdiagR u]; push_cast; ring
  -- Polarize in `ℂ` pointwise, integrate, and polarize back in `ω.H`.
  have hpt (q : M ⧸ A) : prodCoeffMod (A := A) v u₁ u₂ q =
      (((hχ.normCoeffMod v (u₁ + u₂) q ^ 2 : ℝ) : ℂ) -
        (hχ.normCoeffMod v (u₁ - u₂) q ^ 2 : ℝ) +
        ((hχ.normCoeffMod v (u₁ - Complex.I • u₂) q ^ 2 : ℝ) -
          (hχ.normCoeffMod v (u₁ + Complex.I • u₂) q ^ 2 : ℝ)) * Complex.I) / 4 := by
    induction q using QuotientGroup.induction_on with | H x =>
    have h := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) ⟪ω.ρ x v, u₁⟫_ℂ ⟪ω.ρ x v, u₂⟫_ℂ
    have hn (w : ω.H) : hχ.normCoeffMod v w (x : M ⧸ A) = ‖⟪ω.ρ x v, w⟫_ℂ‖ :=
      hχ.normCoeffMod_mk v w x
    rw [prodCoeffMod_mk hχ]
    simp only [hn, inner_add_right, inner_sub_right, inner_smul_right]
    simpa [mul_comm] using h
  have hsub (a b : ω.H) : Integrable (fun q => ((hχ.normCoeffMod v a q ^ 2 : ℝ) : ℂ) -
      (hχ.normCoeffMod v b q ^ 2 : ℝ)) (Measure.haar : Measure (M ⧸ A)) := (hint a).sub (hint b)
  rw [integral_congr_ae (.of_forall hpt), integral_div, integral_add (hsub _ _)
    ((hsub _ _).mul_const _), integral_mul_const, integral_sub (hint _) (hint _),
    integral_sub (hint _) (hint _), hdiag, hdiag, hdiag, hdiag,
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) u₁ u₂]
  simp only [RCLike.I_to_complex, RCLike.ofReal_eq_complex_ofReal]
  ring

end SchurPolarization

/-! ## 2. Lattice box counting and Følner approximation along `H : M →* Multiplicative E` -/

section LatticeBox

/-- Number of integers `k` satisfying `|k + y| ≤ N` and `|k + y - z| ≤ N` lies between
`2N - M₀ - 1` and `2N + 1` whenever `|z| ≤ M₀` and `M₀ + 1 ≤ 2N`. -/
private theorem card_int_box_bounds {N : ℕ} {y z M₀ : ℝ} (hz : |z| ≤ M₀)
    (hN : M₀ + 1 ≤ 2 * (N : ℝ)) :
    let a : ℝ := max (-(N : ℝ) - y) (-(N : ℝ) - y + z)
    let b : ℝ := min ((N : ℝ) - y) ((N : ℝ) - y + z)
    (∀ k : ℤ, (|(k : ℝ) + y| ≤ N ∧ |(k : ℝ) + y - z| ≤ N) ↔ k ∈ Finset.Icc ⌈a⌉ ⌊b⌋) ∧
    2 * (N : ℝ) - M₀ - 1 ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ∧
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ 2 * (N : ℝ) + 1 := by
  intro a b
  have hmem : ∀ k : ℤ, (|(k : ℝ) + y| ≤ N ∧ |(k : ℝ) + y - z| ≤ N) ↔
      k ∈ Finset.Icc ⌈a⌉ ⌊b⌋ := fun k => by
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, max_le_iff, le_min_iff, abs_le, abs_le]
    constructor <;> intro h <;> constructor <;> constructor <;> linarith
  have hba : b - a = 2 * (N : ℝ) - |z| := by
    dsimp only [a, b]
    rcases le_total 0 z with hz0 | hz0
    · rw [abs_of_nonneg hz0, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos hz0, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hceil_lt : (⌈a⌉ : ℝ) < a + 1 := Int.ceil_lt_add_one a
  have hle_ceil : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
  have hlt_floor : b - 1 < (⌊b⌋ : ℝ) := Int.sub_one_lt_floor b
  have hfloor_le : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  have hcard_le : ⌈a⌉ ≤ ⌊b⌋ + 1 := by
    have h1 : (⌈a⌉ : ℝ) < (⌊b⌋ : ℝ) + 2 := by linarith
    have h2 : (⌈a⌉ : ℤ) < ⌊b⌋ + 2 := by exact_mod_cast h1
    omega
  have hcard : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) = (⌊b⌋ : ℝ) - (⌈a⌉ : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hnn : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉ := by omega
    have htoNat : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) = ⌊b⌋ + 1 - ⌈a⌉ := Int.toNat_of_nonneg hnn
    have hcast : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) : ℝ) = (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by
      rw [htoNat]; push_cast; ring
    rw [Int.cast_natCast] at hcast
    linarith
  refine ⟨hmem, ?_, ?_⟩
  · linarith [abs_nonneg z]
  · linarith [abs_nonneg z]

/-- Product-box counting bound in `ℤ^r`. -/
private theorem exists_finset_int_box_card {r : ℕ} (N : ℕ) {M₀ : ℝ}
    (hN : M₀ + 1 ≤ 2 * (N : ℝ)) (y z : Fin r → ℝ) (hz : ∀ i, |z i| ≤ M₀) :
    ∃ F : Finset (Fin r → ℤ),
      (∀ k : Fin r → ℤ, k ∈ F ↔ ∀ i, |(k i : ℝ) + y i| ≤ N ∧ |(k i : ℝ) + y i - z i| ≤ N) ∧
      (2 * (N : ℝ) - M₀ - 1) ^ r ≤ (F.card : ℝ) ∧
      (F.card : ℝ) ≤ (2 * (N : ℝ) + 1) ^ r := by
  let S : Fin r → Finset ℤ := fun i =>
    Finset.Icc ⌈max (-(N : ℝ) - y i) (-(N : ℝ) - y i + z i)⌉
      ⌊min ((N : ℝ) - y i) ((N : ℝ) - y i + z i)⌋
  let F : Finset (Fin r → ℤ) := Fintype.piFinset S
  have hmem : ∀ k : Fin r → ℤ,
      k ∈ F ↔ ∀ i, |(k i : ℝ) + y i| ≤ N ∧ |(k i : ℝ) + y i - z i| ≤ N := by
    intro k
    rw [Fintype.mem_piFinset]
    exact forall_congr' fun i => (card_int_box_bounds (hz i) hN).1 (k i) |>.symm
  have hcard : (F.card : ℝ) = ∏ i : Fin r, ((S i).card : ℝ) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
  refine ⟨F, hmem, ?_, ?_⟩
  · rw [hcard]
    have hnn : 0 ≤ 2 * (N : ℝ) - M₀ - 1 := by linarith
    calc (2 * (N : ℝ) - M₀ - 1) ^ r
        = ∏ _i : Fin r, (2 * (N : ℝ) - M₀ - 1) := by simp
      _ ≤ ∏ i : Fin r, ((S i).card : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => hnn) fun i _ => (card_int_box_bounds (hz i) hN).2.1
  · rw [hcard]
    calc ∏ i : Fin r, ((S i).card : ℝ)
        ≤ ∏ _i : Fin r, (2 * (N : ℝ) + 1) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
          (card_int_box_bounds (hz i) hN).2.2
      _ = (2 * (N : ℝ) + 1) ^ r := by simp

/-- For any constant `c : ℝ`, `((2N + c) / (2N))^r → 1` as `N → ∞`. -/
private theorem tendsto_box_ratio (r : ℕ) (c : ℝ) :
    Tendsto (fun N : ℕ => ((2 * (N : ℝ) + c) / (2 * (N : ℝ))) ^ r) atTop (𝓝 1) := by
  have h0 : Tendsto (fun N : ℕ => 1 + c / (2 * (N : ℝ))) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
  rw [add_zero] at h0
  have hbase : Tendsto (fun N : ℕ => (2 * (N : ℝ) + c) / (2 * (N : ℝ))) atTop (𝓝 1) :=
    h0.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun N hN => by
      have hN' : (2 * (N : ℝ)) ≠ 0 := by positivity
      field_simp [hN'])
  simpa only [one_pow] using hbase.pow r

/-- For `N → ∞`, both `((2N - M₀ - 1)/(2N))^r` and `((2N + 1)/(2N))^r` tend to `1`. -/
private theorem exists_nat_box_ratio_close (r : ℕ) {M₀ ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ M₀ + 1 ≤ 2 * (N : ℝ) ∧
      |((2 * (N : ℝ) - M₀ - 1) / (2 * (N : ℝ))) ^ r - 1| < ε ∧
      |((2 * (N : ℝ) + 1) / (2 * (N : ℝ))) ^ r - 1| < ε := by
  have h1 := tendsto_box_ratio r (-(M₀ + 1))
  have h2 := tendsto_box_ratio r 1
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 h1 ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 h2 ε hε
  let N : ℕ := max (max N₁ N₂) (max 1 ⌈(M₀ + 1) / 2⌉₊)
  have hN0 : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) (le_max_right _ _))
  have hNM : M₀ + 1 ≤ 2 * (N : ℝ) := by
    have hle : (⌈(M₀ + 1) / 2⌉₊ : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.2 (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith [Nat.le_ceil ((M₀ + 1) / 2)]
  refine ⟨N, hN0, hNM, ?_, ?_⟩
  · have h := hN₁ N (le_trans (le_max_left _ _) (le_max_left _ _))
    rw [Real.dist_eq] at h
    convert h using 3
    ring
  · simpa [Real.dist_eq] using hN₂ N (le_trans (le_max_right _ _) (le_max_left _ _))

/-- Measure of the preimage of a finite subset of the range of a homomorphism `p : A →* G'`
whose kernel is open in `A`. -/
private theorem measure_preimage_finset_hom {A E : Type*} [Group A] [AddCommGroup E]
    [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] (p : A →* Multiplicative E)
    (hKo : IsOpen (p.ker : Set A))
    (F : Finset E) (hF : ∀ e ∈ F, ∃ a : A, Multiplicative.toAdd (p a) = e) :
    (Measure.haar : Measure A) ((fun a => Multiplicative.toAdd (p a)) ⁻¹' (F : Set E)) =
      (F.card : ℝ≥0∞) * (Measure.haar : Measure A) (p.ker : Set A) := by
  classical
  let s : E → A := fun e => if h : e ∈ F then (hF e h).choose else 1
  have hsp : ∀ e ∈ F, Multiplicative.toAdd (p (s e)) = e := fun e he => by
    simp only [s, he, ↓reduceDIte]; exact (hF e he).choose_spec
  have hEq : (fun a => Multiplicative.toAdd (p a)) ⁻¹' (F : Set E) =
      ⋃ e ∈ F, (fun t : A => s e * t) '' (p.ker : Set A) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, MonoidHom.mem_ker]
    constructor
    · intro ha
      refine ⟨Multiplicative.toAdd (p a), ha, (s (Multiplicative.toAdd (p a)))⁻¹ * a, ?_,
        mul_inv_cancel_left _ _⟩
      apply Multiplicative.toAdd.injective
      simp [map_mul, map_inv, hsp _ ha]
    · rintro ⟨e, he, t, ht, rfl⟩
      simpa [map_mul, ht, hsp e he] using he
  rw [hEq, measure_biUnion_finset]
  · calc ∑ e ∈ F, (Measure.haar : Measure A) ((fun t : A => s e * t) '' (p.ker : Set A))
        = ∑ _e ∈ F, (Measure.haar : Measure A) (p.ker : Set A) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          have himg : (fun t : A => s e * t) '' (p.ker : Set A) =
              (fun t : A => (s e)⁻¹ * t) ⁻¹' (p.ker : Set A) := by ext x; simp
          rw [himg, measure_preimage_mul]
      _ = (F.card : ℝ≥0∞) * (Measure.haar : Measure A) (p.ker : Set A) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  · intro e₁ he₁ e₂ he₂ hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, h⟩
    have hp := congrArg (fun x => Multiplicative.toAdd (p x)) h
    simp only [map_mul, toAdd_mul, SetLike.mem_coe, MonoidHom.mem_ker] at hp ht₁ ht₂
    rw [ht₁, ht₂, toAdd_one, add_zero, add_zero, hsp e₁ he₁, hsp e₂ he₂] at hp
    exact hne hp.symm
  · intro e _
    exact ((Homeomorph.mulLeft (s e)).isOpenMap _ hKo).measurableSet

/-- Fibre integral of the product of two box cutoffs along `A` for a `ℤ`-basis `b` of `H(A)`. -/
private theorem lattice_box_fibre_integral {M E : Type*} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Subgroup M} (hA : IsClosed (A : Set M))
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : M →* Multiplicative E) (hHcont : Continuous fun m => Multiplicative.toAdd (H m))
    (hker_open : IsOpen ((H.comp A.subtype).ker : Set ↥A))
    (hker_compact : IsCompact ((H.comp A.subtype).ker : Set ↥A))
    {r : ℕ} (b : Basis (Fin r) ℝ E)
    (hb_mem : ∀ k : Fin r → ℤ,
      ∃ a : ↥A, Multiplicative.toAdd (H a) = ∑ i, (k i : ℝ) • b i)
    (hb_int : ∀ a : ↥A, ∀ i : Fin r,
      ∃ k : ℤ, b.repr (Multiplicative.toAdd (H a)) i = (k : ℝ))
    {N : ℕ} {M₀ : ℝ} (hNM : M₀ + 1 ≤ 2 * (N : ℝ)) (x g : M)
    (hg : ∀ i : Fin r, |b.repr (Multiplicative.toAdd (H g)) i| ≤ M₀) :
    letI : LocallyCompactSpace ↥A := hA.locallyCompactSpace
    let H₀ : M → E := fun m => Multiplicative.toAdd (H m)
    let η : M → ℝ := (H₀ ⁻¹' {e : E | ∀ i : Fin r, |b.repr e i| ≤ N}).indicator 1
    let f : ↥A → ℝ := fun a => η ((a : M) * x) * η (g⁻¹ * ((a : M) * x))
    Integrable f Measure.haar ∧
    (2 * (N : ℝ) - M₀ - 1) ^ r *
        (Measure.haar : Measure ↥A).real ((H.comp A.subtype).ker : Set ↥A) ≤
      ∫ a : ↥A, f a ∂Measure.haar ∧
    ∫ a : ↥A, f a ∂Measure.haar ≤
      (2 * (N : ℝ) + 1) ^ r *
        (Measure.haar : Measure ↥A).real ((H.comp A.subtype).ker : Set ↥A) := by
  classical
  have : LocallyCompactSpace ↥A := hA.locallyCompactSpace
  let H₀ : M → E := fun m => Multiplicative.toAdd (H m)
  have hHmul : ∀ u v : M, H₀ (u * v) = H₀ u + H₀ v := fun u v => by simp [H₀, map_mul]
  have hHinv : ∀ u : M, H₀ u⁻¹ = -H₀ u := fun u => by simp [H₀, map_inv]
  let B_N : Set E := {e : E | ∀ i : Fin r, |b.repr e i| ≤ N}
  let η : M → ℝ := (H₀ ⁻¹' B_N).indicator 1
  -- Step 1: enumerate the lattice points `FE` whose shifts stay in `B_N` for `x` and `g⁻¹ x`.
  let y : Fin r → ℝ := fun i => b.repr (H₀ x) i
  let z : Fin r → ℝ := fun i => b.repr (H₀ g) i
  obtain ⟨Fk, hFk_mem, hFk_lo, hFk_hi⟩ := exists_finset_int_box_card N hNM y z hg
  let FE : Finset E := Fk.image (fun k : Fin r → ℤ => ∑ i, (k i : ℝ) • b i)
  have hrepr_sum : ∀ (k : Fin r → ℤ) (i : Fin r),
      b.repr (∑ j, (k j : ℝ) • b j) i = (k i : ℝ) := fun k i => by
    change b.coord i (∑ j, (k j : ℝ) • b j) = (k i : ℝ)
    rw [map_sum]
    simp [map_smul, b.coord_apply, b.repr_self, Finsupp.single_apply]
  have hinj : Function.Injective (fun k : Fin r → ℤ => ∑ i, (k i : ℝ) • b i) := fun k₁ k₂ h => by
    funext i
    have hi := congrArg (fun e => b.repr e i) h
    rw [hrepr_sum k₁ i, hrepr_sum k₂ i] at hi
    exact_mod_cast hi
  have hFE_card : FE.card = Fk.card := Finset.card_image_of_injective Fk hinj
  have hFE_range : ∀ e ∈ FE, ∃ a : ↥A, Multiplicative.toAdd ((H.comp A.subtype) a) = e := by
    intro e he
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 he
    exact hb_mem k
  -- Step 2: identify the product of indicators on `A` with the indicator of `S_A = H₀⁻¹(FE)`.
  let S_A : Set ↥A := (fun a : ↥A => H₀ a) ⁻¹' (FE : Set E)
  have hprod_eq : (fun a : ↥A => η ((a : M) * x) * η (g⁻¹ * ((a : M) * x))) = S_A.indicator 1 := by
    funext a
    have ha_mem : a ∈ S_A ↔ H₀ ((a : M) * x) ∈ B_N ∧ H₀ (g⁻¹ * ((a : M) * x)) ∈ B_N := by
      simp only [S_A, Set.mem_preimage, Finset.mem_coe, FE, Finset.mem_image]
      constructor
      · rintro ⟨k, hk, hka⟩
        have hk' := (hFk_mem k).1 hk
        have hrep : ∀ i, b.repr (H₀ a) i = (k i : ℝ) := fun i => by rw [← hka, hrepr_sum]
        refine ⟨fun i => ?_, fun i => ?_⟩
        · rw [hHmul, map_add, add_apply, hrep i]; exact (hk' i).1
        · rw [hHmul, hHmul, hHinv, map_add, map_add, map_neg, add_apply, add_apply,
            _root_.neg_apply, hrep i]
          have : -(b.repr (H₀ g) i) + ((k i : ℝ) + b.repr (H₀ x) i) =
              (k i : ℝ) + y i - z i := by dsimp [y, z]; ring
          rw [this]; exact (hk' i).2
      · rintro ⟨h1, h2⟩
        obtain ⟨k, hk⟩ := Classical.axiomOfChoice (hb_int a)
        refine ⟨k, (hFk_mem k).2 fun i => ?_, ?_⟩
        · have h1i := h1 i
          have h2i := h2 i
          rw [hHmul, map_add, add_apply, hk i] at h1i
          rw [hHmul, hHmul, hHinv, map_add, map_add, map_neg, add_apply, add_apply,
            _root_.neg_apply, hk i] at h2i
          have : -(b.repr (H₀ g) i) + ((k i : ℝ) + b.repr (H₀ x) i) =
              (k i : ℝ) + y i - z i := by dsimp [y, z]; ring
          rw [this] at h2i
          exact ⟨h1i, h2i⟩
        · conv_rhs => rw [← b.sum_repr (H₀ a)]
          exact Finset.sum_congr rfl fun i _ => by rw [hk i]
    by_cases h1 : H₀ ((a : M) * x) ∈ B_N <;> by_cases h2 : H₀ (g⁻¹ * ((a : M) * x)) ∈ B_N
    · have hm : a ∈ S_A := ha_mem.2 ⟨h1, h2⟩; simp [η, h1, h2, hm]
    · have hm : a ∉ S_A := fun h => h2 (ha_mem.1 h).2; simp [η, h1, h2, hm]
    · have hm : a ∉ S_A := fun h => h1 (ha_mem.1 h).1; simp [η, h1, h2, hm]
    · have hm : a ∉ S_A := fun h => h1 (ha_mem.1 h).1; simp [η, h1, h2, hm]
  -- Step 3: compute the Haar measure of `S_A` as `|Fk| · vol(ker H|_A)`.
  have hSA_meas : MeasurableSet S_A := by
    have : S_A = ⋃ e ∈ FE, (fun a : ↥A => H₀ a) ⁻¹' {e} := by ext a; simp [S_A]
    rw [this]
    exact Finset.measurableSet_biUnion FE fun e _ =>
      (isClosed_singleton.preimage (hHcont.comp continuous_subtypeVal)).measurableSet
  have hmeas_SA : (Measure.haar : Measure ↥A) S_A =
      (Fk.card : ℝ≥0∞) * (Measure.haar : Measure ↥A) ((H.comp A.subtype).ker : Set ↥A) := by
    rw [← hFE_card]
    exact measure_preimage_finset_hom (H.comp A.subtype) hker_open FE hFE_range
  have hSA_fin : (Measure.haar : Measure ↥A) S_A < ∞ := by
    rw [hmeas_SA]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hker_compact.measure_lt_top
  have hint : Integrable (S_A.indicator (1 : ↥A → ℝ)) Measure.haar :=
    (integrable_indicator_iff hSA_meas).2 (integrableOn_const (hs := hSA_fin.ne))
  have hint_val : ∫ a : ↥A, η ((a : M) * x) * η (g⁻¹ * ((a : M) * x)) ∂Measure.haar =
      (Fk.card : ℝ) * (Measure.haar : Measure ↥A).real ((H.comp A.subtype).ker : Set ↥A) := by
    rw [hprod_eq, integral_indicator_one hSA_meas, Measure.real, hmeas_SA,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
  have hA₀_nn : 0 ≤ (Measure.haar : Measure ↥A).real ((H.comp A.subtype).ker : Set ↥A) :=
    ENNReal.toReal_nonneg
  refine ⟨hprod_eq.symm ▸ hint, ?_, ?_⟩
  · rw [hint_val]; exact mul_le_mul_of_nonneg_right hFk_lo hA₀_nn
  · rw [hint_val]; exact mul_le_mul_of_nonneg_right hFk_hi hA₀_nn

/-- Extract a `Fin r`-indexed `ℤ`-basis of a full-rank lattice `Λ ⊆ E`. -/
private theorem exists_lattice_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : AddSubgroup E) (hdisc : DiscreteTopology Λ.toIntSubmodule)
    (hspan : Submodule.span ℝ (Λ.toIntSubmodule : Set E) = ⊤) :
    ∃ (r : ℕ) (b : Basis (Fin r) ℝ E),
      (∀ k : Fin r → ℤ, (∑ i, (k i : ℝ) • b i) ∈ Λ) ∧
      (∀ e ∈ Λ, ∀ i : Fin r, ∃ k : ℤ, b.repr e i = (k : ℝ)) := by
  classical
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨hspan⟩
  have : Module.Free ℤ Λ.toIntSubmodule := ZLattice.module_free ℝ _
  have : Module.Finite ℤ Λ.toIntSubmodule := ZLattice.module_finite ℝ _
  let bZ := Module.Free.chooseBasis ℤ Λ.toIntSubmodule
  let eFin := Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ Λ.toIntSubmodule)
  let r : ℕ := Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ.toIntSubmodule)
  let b : Basis (Fin r) ℝ E := (bZ.ofZLatticeBasis ℝ Λ.toIntSubmodule).reindex eFin
  have hb_eq : ∀ j : Fin r, b j = (bZ (eFin.symm j) : E) := fun j => by
    simp only [b, Basis.reindex_apply, Module.Basis.ofZLatticeBasis_apply]
  refine ⟨r, b, fun k => Λ.sum_mem fun i _ => ?_, fun e he i => ?_⟩
  · have hi : b i ∈ Λ := by rw [hb_eq i]; exact (bZ (eFin.symm i)).property
    rw [Int.cast_smul_eq_zsmul ℝ (k i) (b i)]
    exact Λ.zsmul_mem hi (k i)
  · let x : Λ.toIntSubmodule := ⟨e, he⟩
    refine ⟨bZ.repr x (eFin.symm i), ?_⟩
    have hx : e = ∑ j : Fin r, ((bZ.repr x (eFin.symm j) : ℤ) : ℝ) • b j := by
      have hsum : (∑ j, bZ.repr x j • (bZ j : E)) = e := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (bZ.sum_repr x)
      rw [← hsum]
      refine (eFin.symm.sum_comp fun j => bZ.repr x j • (bZ j : E)).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_smul_eq_zsmul ℝ, hb_eq j]
    conv_lhs => rw [hx]
    change b.coord i (∑ j, ((bZ.repr x (eFin.symm j) : ℤ) : ℝ) • b j) = _
    rw [map_sum]
    simp [map_smul, b.coord_apply, b.repr_self, Finsupp.single_apply]

end LatticeBox

/-! ## 3. Main theorem: `IsSquareIntegrableMod A ω → WeaklyContainedIn ω (leftRegular M)` -/

section Main

variable {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]

/-- The cutoff matrix coefficient `Ψ(x) = c_N · η(x) · ⟪ω(x) v, v⟫` lies in `L²(M)`. -/
private theorem memLp_cutoff_coeff {A : Subgroup M} [A.Normal] (hA : IsClosed (A : Set M))
    [LocallyCompactSpace ↥A] [MeasurableSpace (M ⧸ A)] [BorelSpace (M ⧸ A)]
    [(Measure.haar : Measure ↥A).IsMulRightInvariant]
    {cW : ℝ≥0∞} (hcWtop : cW ≠ ⊤)
    (hmW : IsWeilMeasure A.subtype (Measure.haar : Measure M) (Measure.haar : Measure ↥A)
      ((cW • (Measure.haar : Measure (M ⧸ A))).map (normalQuotHomeomorph A)))
    {ω : UnitaryRep M} (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A)
    {v : ω.H} (hL : MemLp (hχ.normCoeffMod v v) 2 (Measure.haar : Measure (M ⧸ A)))
    {c_N C_fib : ℝ} (hcN0 : 0 ≤ c_N)
    {η : M → ℝ} (hη_meas : Measurable η) (hη0 : ∀ x, 0 ≤ η x)
    (hfib : ∀ x : M, Integrable (fun a : ↥A => η ((a : M) * x) ^ 2) Measure.haar ∧
      ∫ a : ↥A, η ((a : M) * x) ^ 2 ∂Measure.haar ≤ C_fib) :
    MemLp (fun x => (c_N : ℂ) * (η x : ℂ) * ⟪ω.ρ x v, v⟫_ℂ) 2 (Measure.haar : Measure M) := by
  let Ψ : M → ℂ := fun x => (c_N : ℂ) * (η x : ℂ) * ⟪ω.ρ x v, v⟫_ℂ
  have hΨ_meas : Measurable Ψ :=
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hη_meas)).mul
      ((ω.strongCont v).inner continuous_const).measurable
  -- Step 1: reduce `MemLp Ψ 2` to finiteness of the iterated Weil `lintegral`.
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hΨ_meas.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  change ∫⁻ x : M, ‖Ψ x‖ₑ ^ 2 ∂Measure.haar < ∞
  rw [lintegral_eq_lintegral_normal_quotient A hA hmW (hΨ_meas.eNorm.pow_const 2)]
  -- Step 2: bound each `A`-fibre integral using `normCoeffMod_mk` and `hfib`.
  have hfib_le : ∀ q : M ⧸ A,
      ∫⁻ a : ↥A, ‖Ψ ((a : M) * Quotient.out q)‖ₑ ^ 2 ∂Measure.haar ≤
        ENNReal.ofReal (c_N ^ 2 * C_fib) * ‖hχ.normCoeffMod v v q‖ₑ ^ 2 := fun q => by
    let x := Quotient.out q
    have hnorm : ∀ a : ↥A, ‖Ψ ((a : M) * x)‖ₑ ^ 2 =
        ENNReal.ofReal (c_N ^ 2 * η ((a : M) * x) ^ 2) *
          ‖hχ.normCoeffMod v v q‖ₑ ^ 2 := fun a => by
      have hmk : (QuotientGroup.mk ((a : M) * x) : M ⧸ A) = q := by
        calc (QuotientGroup.mk ((a : M) * x) : M ⧸ A)
            = QuotientGroup.mk x := QuotientGroup.eq.2 (by
                have : ((a : M) * x)⁻¹ * x = x⁻¹ * (a : M)⁻¹ * x := by group
                rw [this]
                simpa only [inv_inv] using ‹A.Normal›.conj_mem _ (A.inv_mem a.property) x⁻¹)
          _ = q := Quotient.out_eq q
      have h1 : ‖⟪ω.ρ ((a : M) * x) v, v⟫_ℂ‖ = hχ.normCoeffMod v v q := by
        rw [← hmk, hχ.normCoeffMod_mk]; rfl
      dsimp only [Ψ]
      rw [eNorm_mul, eNorm_mul, mul_pow, mul_pow,
        show ‖(c_N : ℂ)‖ₑ = ENNReal.ofReal c_N by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hcN0],
        show ‖(η ((a : M) * x) : ℂ)‖ₑ = ENNReal.ofReal (η ((a : M) * x)) by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hη0 _)],
        show ‖⟪ω.ρ ((a : M) * x) v, v⟫_ℂ‖ₑ = ‖hχ.normCoeffMod v v q‖ₑ by
          rw [← ofReal_norm, h1, Real.eNorm_eq_ofReal (hχ.normCoeffMod_nonneg v v q)],
        ← ENNReal.ofReal_pow hcN0, ← ENNReal.ofReal_pow (hη0 _),
        ← ENNReal.ofReal_mul (sq_nonneg _)]
    change ∫⁻ a : ↥A, ‖Ψ ((a : M) * x)‖ₑ ^ 2 ∂Measure.haar ≤ _
    simp_rw [hnorm]
    have hmeas_a : Measurable fun a : ↥A => ENNReal.ofReal (c_N ^ 2 * η ((a : M) * x) ^ 2) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul
          ((hη_meas.comp (continuous_subtypeVal.mul continuous_const).measurable).pow_const 2))
    rw [lintegral_mul_const _ hmeas_a]
    refine mul_le_mul' ?_ le_rfl
    obtain ⟨hint, hle⟩ := hfib x
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul (c_N ^ 2))
      (.of_forall fun a => mul_nonneg (sq_nonneg _) (sq_nonneg _)), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
  -- Step 3: integrate the fibre bound over `M ⧸ A` using `MemLp (normCoeffMod v v) 2`.
  have hL_fin : ∫⁻ q : M ⧸ A, ‖hχ.normCoeffMod v v q‖ₑ ^ 2 ∂Measure.haar < ∞ := by
    have h2 := hL.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hL.aestronglyMeasurable] at h2
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h2
  refine ENNReal.mul_lt_top hcWtop.lt_top ?_
  calc ∫⁻ q : M ⧸ A, ∫⁻ a : ↥A, ‖Ψ ((a : M) * Quotient.out q)‖ₑ ^ 2 ∂Measure.haar ∂Measure.haar
      ≤ ∫⁻ q : M ⧸ A,
          ENNReal.ofReal (c_N ^ 2 * C_fib) * ‖hχ.normCoeffMod v v q‖ₑ ^ 2 ∂Measure.haar :=
        lintegral_mono hfib_le
    _ = ENNReal.ofReal (c_N ^ 2 * C_fib) *
          ∫⁻ q : M ⧸ A, ‖hχ.normCoeffMod v v q‖ₑ ^ 2 ∂Measure.haar :=
        lintegral_const_mul _
          ((hχ.continuous_normCoeffMod ω.strongCont v v).measurable.eNorm.pow_const 2)
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL_fin

omit [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] in
/-- Pointwise factorization of the shifted cutoff product `star (Ψ (g⁻¹ * (a * x))) * Ψ (a * x)`. -/
private theorem star_cutoff_mul_cutoff {A : Subgroup M} [A.Normal] {ω : UnitaryRep M}
    (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A) (v : ω.H) (c_N : ℝ) (η : M → ℝ)
    (g : M) (q : M ⧸ A) (a : ↥A) :
    let Ψ : M → ℂ := fun x => (c_N : ℂ) * (η x : ℂ) * ⟪ω.ρ x v, v⟫_ℂ
    star (Ψ (g⁻¹ * ((a : M) * Quotient.out q))) * Ψ ((a : M) * Quotient.out q) =
      (((c_N ^ 2 * (η ((a : M) * Quotient.out q) *
        η (g⁻¹ * ((a : M) * Quotient.out q))) : ℝ) : ℂ)) *
        prodCoeffMod (A := A) v (ω.ρ g v) v q := by
  let x := Quotient.out q
  have ha_left : conj ⟪ω.ρ (g⁻¹ * ((a : M) * x)) v, v⟫_ℂ * ⟪ω.ρ ((a : M) * x) v, v⟫_ℂ =
      prodCoeffMod (A := A) v (ω.ρ g v) v q := by
    have h1 : ⟪ω.ρ (g⁻¹ * ((a : M) * x)) v, v⟫_ℂ = ⟪ω.ρ ((a : M) * x) v, ω.ρ g v⟫_ℂ := by
      have hmul : ω.ρ (g⁻¹ * ((a : M) * x)) v = ω.ρ g⁻¹ (ω.ρ ((a : M) * x) v) := by
        rw [map_mul]; rfl
      rw [hmul]
      change ⟪ω.toContRepresentation g⁻¹ (ω.ρ ((a : M) * x) v), v⟫_ℂ = _
      rw [ω.isUnitary.inner_map_left, inv_inv]; rfl
    rw [h1]
    have ha_conj : (a : M) * x = x * (x⁻¹ * (a : M) * x) := by group
    have ha' : x⁻¹ * (a : M) * x ∈ A := by
      simpa only [inv_inv] using ‹A.Normal›.conj_mem _ a.property x⁻¹
    rw [ha_conj, coeff_mul_invariant hχ v (ω.ρ g v) v x ha']
    conv_rhs => rw [← Quotient.out_eq q]
    rw [prodCoeffMod_mk hχ]
  dsimp only
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
    Complex.ofReal_pow]
  rw [← ha_left]
  ring

omit [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] in
/-- AM–GM bound on `∫_{M/A} ‖prodCoeffMod v (ω g v) v q‖ dq` from the diagonal Schur integral. -/
private theorem integral_norm_prodCoeffMod_le {A : Subgroup M} [A.Normal]
    [MeasurableSpace (M ⧸ A)] {μ : Measure (M ⧸ A)} {ω : UnitaryRep M}
    (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A) {d₀ : ℝ}
    (hL : ∀ u w : ω.H, MemLp (hχ.normCoeffMod u w) 2 μ) (v : ω.H)
    (hdiagR : ∀ u : ω.H, ∫ q : M ⧸ A, hχ.normCoeffMod v u q ^ 2 ∂μ = ‖v‖ ^ 2 * ‖u‖ ^ 2 / d₀)
    (g : M) :
    ∫ q : M ⧸ A, ‖prodCoeffMod (A := A) v (ω.ρ g v) v q‖ ∂μ ≤
      ‖v‖ ^ 2 * ‖v‖ ^ 2 / d₀ := by
  rw [show (fun q => ‖prodCoeffMod (A := A) v (ω.ρ g v) v q‖) =
      fun q => hχ.normCoeffMod v (ω.ρ g v) q * hχ.normCoeffMod v v q from
    funext (norm_prodCoeffMod_eq hχ v (ω.ρ g v) v)]
  have hi1 : Integrable (fun q => hχ.normCoeffMod v (ω.ρ g v) q ^ 2) μ :=
    (hL v (ω.ρ g v)).integrable_sq
  have hi2 : Integrable (fun q => hχ.normCoeffMod v v q ^ 2) μ := (hL v v).integrable_sq
  have hle_am : ∀ q : M ⧸ A, hχ.normCoeffMod v (ω.ρ g v) q * hχ.normCoeffMod v v q ≤
      (hχ.normCoeffMod v (ω.ρ g v) q ^ 2 + hχ.normCoeffMod v v q ^ 2) / 2 := fun q => by
    nlinarith [sq_nonneg (hχ.normCoeffMod v (ω.ρ g v) q - hχ.normCoeffMod v v q)]
  calc ∫ q : M ⧸ A, hχ.normCoeffMod v (ω.ρ g v) q * hχ.normCoeffMod v v q ∂μ
      ≤ ∫ q : M ⧸ A, (hχ.normCoeffMod v (ω.ρ g v) q ^ 2 + hχ.normCoeffMod v v q ^ 2) / 2 ∂μ :=
        integral_mono ((hL v (ω.ρ g v)).integrable_mul (hL v v)) ((hi1.add hi2).div_const 2) hle_am
    _ = (∫ q : M ⧸ A, hχ.normCoeffMod v (ω.ρ g v) q ^ 2 ∂μ +
          ∫ q : M ⧸ A, hχ.normCoeffMod v v q ^ 2 ∂μ) / 2 := by
        rw [integral_div, integral_add hi1 hi2]
    _ = ‖v‖ ^ 2 * ‖v‖ ^ 2 / d₀ := by
        have hnorm : ‖ω.ρ g v‖ = ‖v‖ := ω.isUnitary.norm_map g v
        rw [hdiagR (ω.ρ g v), hdiagR v, hnorm]; ring

/-- Core quantitative estimate: if every `A`-fibre integral of `η(a x) η(g⁻¹ a x)` lies within
relative error `δ` of `V_box`, then `‖⟪ω(g) v, v⟫ - regCoeff Ψ g‖ ≤ δ * ‖v‖²`. -/
private theorem norm_coeff_sub_regCoeff_le {A : Subgroup M} [A.Normal] (hA : IsClosed (A : Set M))
    [LocallyCompactSpace ↥A] [MeasurableSpace (M ⧸ A)] [BorelSpace (M ⧸ A)]
    [(Measure.haar : Measure ↥A).IsMulRightInvariant]
    {cW : ℝ≥0∞} (hcW0 : cW ≠ 0) (hcWtop : cW ≠ ⊤)
    (hmW : IsWeilMeasure A.subtype (Measure.haar : Measure M) (Measure.haar : Measure ↥A)
      ((cW • (Measure.haar : Measure (M ⧸ A))).map (normalQuotHomeomorph A)))
    {ω : UnitaryRep M} (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hL : ∀ u w : ω.H, MemLp (hχ.normCoeffMod u w) 2 (Measure.haar : Measure (M ⧸ A)))
    {v : ω.H} (hv : v ≠ 0)
    (hdiagR : ∀ u : ω.H, ∫ q : M ⧸ A, hχ.normCoeffMod v u q ^ 2 ∂Measure.haar =
      ‖v‖ ^ 2 * ‖u‖ ^ 2 / d₀)
    (hpol : ∀ u₁ u₂ : ω.H,
      ∫ q : M ⧸ A, prodCoeffMod (A := A) v u₁ u₂ q ∂Measure.haar =
        ((‖v‖ ^ 2 / d₀ : ℝ) : ℂ) * ⟪u₁, u₂⟫_ℂ)
    {c_N V_box δ : ℝ} (hV_pos : 0 < V_box) (hδ_nn : 0 ≤ δ)
    (hcN_sq : c_N ^ 2 = (cW.toReal * (‖v‖ ^ 2 / d₀) * V_box)⁻¹)
    {η : M → ℝ}
    (hΨ_memLp : MemLp (fun x => (c_N : ℂ) * (η x : ℂ) * ⟪ω.ρ x v, v⟫_ℂ) 2
      (Measure.haar : Measure M))
    {g : M}
    (h1_ratio_le : ∀ q : M ⧸ A,
      |1 - (∫ a : ↥A, η ((a : M) * Quotient.out q) *
        η (g⁻¹ * ((a : M) * Quotient.out q)) ∂Measure.haar) / V_box| ≤ δ) :
    let Ψ : M → ℂ := fun x => (c_N : ℂ) * (η x : ℂ) * ⟪ω.ρ x v, v⟫_ℂ
    ‖⟪ω.ρ g v, v⟫_ℂ - regCoeff Ψ g‖ ≤ δ * ‖v‖ ^ 2 := by
  intro Ψ
  rw [regCoeff]
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  have hcW_pos : 0 < cW.toReal := ENNReal.toReal_pos hcW0 hcWtop
  set α_norm : ℝ := cW.toReal * (‖v‖ ^ 2 / d₀)
  have hα_pos : 0 < α_norm := by positivity
  -- Step 1: disintegrate `regCoeff Ψ g` over `M ⧸ A` and `A` via Weil's formula.
  have hΨ_shift : MemLp (fun x : M => Ψ (g⁻¹ * x)) 2 (Measure.haar : Measure M) :=
    hΨ_memLp.comp_measurePreserving (measurePreserving_mul_left Measure.haar g⁻¹)
  have hint_prod : Integrable (fun x : M => star (Ψ (g⁻¹ * x)) * Ψ x) (Measure.haar : Measure M) :=
    (hΨ_shift.star).integrable_mul hΨ_memLp
  have hweil := hmW.integrable_fibre_and_integral_eq hA.isClosedEmbedding_subtypeVal hint_prod
  let eA := normalQuotHomeomorph A
  let F_int : M ⧸ A → ℝ := fun q =>
    ∫ a : ↥A, η ((a : M) * Quotient.out q) * η (g⁻¹ * ((a : M) * Quotient.out q)) ∂Measure.haar
  have hfib_eq : ∀ q : M ⧸ A,
      (cW.toReal : ℂ) * (∫ a : ↥A,
        star (Ψ (g⁻¹ * ((a : M) * CosetSpace.out A.subtype (eA q)))) *
          Ψ ((a : M) * CosetSpace.out A.subtype (eA q)) ∂Measure.haar) =
      ((cW.toReal * c_N ^ 2 * F_int q : ℝ) : ℂ) *
        prodCoeffMod (A := A) v (ω.ρ g v) v q := fun q => by
    have hf := integral_fibre_out_mk A.subtype (Measure.haar : Measure ↥A)
      (fun x => star (Ψ (g⁻¹ * x)) * Ψ x) (Quotient.out q)
    simp only [Subgroup.coe_subtype] at hf
    rw [← mk_out_eq_normalQuotHomeomorph, hf,
      integral_congr_ae (.of_forall fun a => star_cutoff_mul_cutoff hχ v c_N η g q a),
      integral_mul_const, integral_complex_ofReal, integral_const_mul]
    push_cast; ring
  have hI_val : ∫ x : M, star (Ψ (g⁻¹ * x)) * Ψ x ∂Measure.haar =
      ∫ q : M ⧸ A, ((cW.toReal * c_N ^ 2 * F_int q : ℝ) : ℂ) *
        prodCoeffMod (A := A) v (ω.ρ g v) v q ∂Measure.haar := by
    rw [hweil.2.2, eA.measurableEmbedding.integral_map, integral_smul_measure]
    change (cW.toReal : ℝ) • ∫ q : M ⧸ A, (∫ a : ↥A,
      star (Ψ (g⁻¹ * ((a : M) * CosetSpace.out A.subtype (eA q)))) *
        Ψ ((a : M) * CosetSpace.out A.subtype (eA q)) ∂Measure.haar) ∂Measure.haar = _
    rw [Complex.real_smul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall hfib_eq)
  -- Step 2: rewrite `⟪ω(g) v, v⟫` as an integral over `M ⧸ A` via polarized Schur orthogonality.
  have htarget : ⟪ω.ρ g v, v⟫_ℂ =
      ∫ q : M ⧸ A, ((α_norm⁻¹ * cW.toReal : ℝ) : ℂ) *
        prodCoeffMod (A := A) v (ω.ρ g v) v q ∂Measure.haar := by
    rw [integral_const_mul, hpol (ω.ρ g v) v]
    have h1 : ((α_norm⁻¹ * cW.toReal : ℝ) : ℂ) * ((‖v‖ ^ 2 / d₀ : ℝ) : ℂ) = 1 := by
      have : α_norm⁻¹ * cW.toReal * (‖v‖ ^ 2 / d₀) = 1 := by
        dsimp only [α_norm]; field_simp [hcW_pos.ne', hv2.ne', hd₀.ne']
      exact_mod_cast this
    rw [← mul_assoc, h1, one_mul]
  have hint1 : Integrable (fun q : M ⧸ A => ((α_norm⁻¹ * cW.toReal : ℝ) : ℂ) *
      prodCoeffMod (A := A) v (ω.ρ g v) v q) Measure.haar :=
    (integrable_prodCoeffMod hχ hL v (ω.ρ g v) v).const_mul _
  have hint2 : Integrable (fun q : M ⧸ A => ((cW.toReal * c_N ^ 2 * F_int q : ℝ) : ℂ) *
      prodCoeffMod (A := A) v (ω.ρ g v) v q) Measure.haar := by
    have hm1 : Integrable (fun q : M ⧸ A => ∫ a : ↥A,
        star (Ψ (g⁻¹ * ((a : M) * CosetSpace.out A.subtype (eA q)))) *
          Ψ ((a : M) * CosetSpace.out A.subtype (eA q)) ∂Measure.haar) (cW • Measure.haar) :=
      eA.measurableEmbedding.integrable_map_iff.1 hweil.2.1
    exact (((integrable_smul_measure hcW0 hcWtop).1 hm1).const_mul _).congr (.of_forall hfib_eq)
  -- Step 3: subtract and bound by `δ · ‖v‖²` using `integral_norm_prodCoeffMod_le`.
  have hsub_eq : ∀ q : M ⧸ A,
      ((α_norm⁻¹ * cW.toReal : ℝ) : ℂ) * prodCoeffMod (A := A) v (ω.ρ g v) v q -
        ((cW.toReal * c_N ^ 2 * F_int q : ℝ) : ℂ) * prodCoeffMod (A := A) v (ω.ρ g v) v q =
      (((α_norm⁻¹ * cW.toReal) * (1 - F_int q / V_box) : ℝ) : ℂ) *
        prodCoeffMod (A := A) v (ω.ρ g v) v q := fun q => by
    rw [← sub_mul]; congr 1; rw [hcN_sq]; push_cast
    have hVne : (V_box : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hV_pos.ne'
    have hαne : (α_norm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα_pos.ne'
    field_simp [hVne, hαne]
  rw [htarget, hI_val, ← integral_sub hint1 hint2]
  simp_rw [hsub_eq]
  have hcs := integral_norm_prodCoeffMod_le hχ hL v hdiagR g
  calc ‖∫ q : M ⧸ A, (((α_norm⁻¹ * cW.toReal) * (1 - F_int q / V_box) : ℝ) : ℂ) *
          prodCoeffMod (A := A) v (ω.ρ g v) v q ∂Measure.haar‖
      ≤ ∫ q : M ⧸ A, ‖(((α_norm⁻¹ * cW.toReal) * (1 - F_int q / V_box) : ℝ) : ℂ) *
          prodCoeffMod (A := A) v (ω.ρ g v) v q‖ ∂Measure.haar := norm_integral_le_integral_norm _
    _ ≤ ∫ q : M ⧸ A, (α_norm⁻¹ * cW.toReal * δ) *
          ‖prodCoeffMod (A := A) v (ω.ρ g v) v q‖ ∂Measure.haar := by
        refine integral_mono (((hint1.sub hint2).congr (.of_forall hsub_eq)).norm)
          ((integrable_prodCoeffMod hχ hL v (ω.ρ g v) v).norm.const_mul _) fun q => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h1_ratio_le q) (by positivity)) (norm_nonneg _)
    _ = (α_norm⁻¹ * cW.toReal * δ) *
          ∫ q : M ⧸ A, ‖prodCoeffMod (A := A) v (ω.ρ g v) v q‖ ∂Measure.haar :=
        integral_const_mul _ _
    _ ≤ (α_norm⁻¹ * cW.toReal * δ) * (‖v‖ ^ 2 * ‖v‖ ^ 2 / d₀) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = δ * ‖v‖ ^ 2 := by
        dsimp only [α_norm]; field_simp [hcW_pos.ne', hv2.ne', hd₀.ne']

/-- **Square-integrable representations modulo a split centre are weakly contained in the left
regular representation**: if `M` is unimodular, `A ≤ M` is closed and normal, and
`H : M →* Multiplicative E` is a homomorphism into a finite-dimensional real normed space
(continuous on `Multiplicative.toAdd ∘ H`) such that `ker(H|_A)` is compact open in `A` and
`H(A)` is a discrete cocompact `ℤ`-lattice in `E`, then every representation `ω` of `M` that is
square-integrable modulo `A` satisfies `WeaklyContainedIn ω (leftRegular M)`.

Non-archimedean form of a split centre (`ker(H|_A)` compact open, `H(A)` a discrete `ℤ`-lattice);
over `ℝ` and `ℂ`, the counterpart has `ker(H|_A)` compact and `H(A) = E` (a vector group modulo a
compact subgroup) and uses box volumes on `E` instead of lattice counting. -/
theorem IsSquareIntegrableMod.weaklyContainedIn_leftRegular
    [(Measure.haar : Measure M).IsMulRightInvariant]
    {A : Subgroup M} [A.Normal] (hA : IsClosed (A : Set M))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : M →* Multiplicative E) (hHcont : Continuous fun m => Multiplicative.toAdd (H m))
    (hker_open : IsOpen ((H.comp A.subtype).ker : Set ↥A))
    (hker_compact : IsCompact ((H.comp A.subtype).ker : Set ↥A))
    (Λ : AddSubgroup E) (hΛ : ∀ e : E, e ∈ Λ ↔ ∃ a : ↥A, Multiplicative.toAdd (H a) = e)
    (hdisc : DiscreteTopology Λ.toIntSubmodule)
    (hspan : Submodule.span ℝ (Λ.toIntSubmodule : Set E) = ⊤)
    {ω : UnitaryRep M} (hω : IsSquareIntegrableMod A ω) :
    WeaklyContainedIn ω (leftRegular M) := by
  classical
  -- Step 1: Borel σ-algebra on `M ⧸ A`, unimodularity, Weil measure, and `ℤ`-basis of `Λ`.
  borelize (M ⧸ A)
  have : IsClosed (A : Set M) := hA
  have : LocallyCompactSpace ↥A := hA.locallyCompactSpace
  have : SecondCountableTopology ↥A := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology (M ⧸ A) :=
    TopologicalSpace.Quotient.secondCountableTopology QuotientGroup.isOpenMap_coe
  let A₀ : Subgroup ↥A := (H.comp A.subtype).ker
  have hH_conj : ∀ (m : M) (a : ↥A), a ∈ A₀ → (MulAut.conjNormal m a : ↥A) ∈ A₀ := fun m a ha => by
    change H (m * (a : M) * m⁻¹) = 1
    have ha1 : H (a : M) = 1 := ha
    simp [map_mul, map_inv, ha1]
  obtain ⟨hchar, hA_right, hQ_right⟩ :=
    unimodular_of_invariant_compactOpen A hA hker_open hker_compact hH_conj
  have : (Measure.haar : Measure ↥A).IsMulRightInvariant := hA_right
  have : (Measure.haar : Measure (M ⧸ A)).IsMulRightInvariant := hQ_right
  obtain ⟨cW, hcW0, hcWtop, hmW⟩ := exists_isWeilMeasure_normal_quotient A hA hchar
  obtain ⟨r, b, hb_mem, hb_int⟩ := exists_lattice_basis Λ hdisc hspan
  -- Step 2: fix `v`, compact `Q`, `ε > 0`; obtain Schur orthogonality and box size `N`.
  intro v Q hQ ε hε
  by_cases hv : v = 0
  · subst hv; exact ⟨0, Fin.elim0, fun _ _ => by simpa using hε⟩
  obtain ⟨hχ, d₀, hd₀, hL, hdiagR, hpol⟩ := exists_integral_prodCoeffMod_eq hA hω hv
  let H₀ : M → E := fun m => Multiplicative.toAdd (H m)
  have hQ_bd : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ g ∈ Q, ∀ i : Fin r, |b.repr (H₀ g) i| ≤ M₀ := by
    let f : M → ℝ := fun g => ∑ i : Fin r, |b.repr (H₀ g) i|
    have hfcont : Continuous f :=
      continuous_finsetSum _ fun i _ =>
        ((b.coord i).continuous_of_finiteDimensional.comp hHcont).abs
    rcases Q.eq_empty_or_nonempty with rfl | hQne
    · exact ⟨0, le_rfl, fun _ h => h.elim⟩
    obtain ⟨g₀, _, hg₀⟩ := hQ.exists_isMaxOn hQne hfcont.continuousOn
    refine ⟨f g₀, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun g hg i => ?_⟩
    exact (Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (show f g ≤ f g₀ from hg₀ hg)
  obtain ⟨M₀, hM₀, hQ_le⟩ := hQ_bd
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  obtain ⟨N, hN0, hNM, hrat1, hrat2⟩ :=
    exists_nat_box_ratio_close r (M₀ := M₀) (ε := ε / ‖v‖ ^ 2) (by positivity)
  have hA₀_pos : 0 < (Measure.haar : Measure ↥A).real (A₀ : Set ↥A) :=
    ENNReal.toReal_pos (hker_open.measure_pos _ ⟨1, A₀.one_mem⟩).ne' hker_compact.measure_lt_top.ne
  have hcW_pos : 0 < cW.toReal := ENNReal.toReal_pos hcW0 hcWtop
  set α_norm : ℝ := cW.toReal * (‖v‖ ^ 2 / d₀)
  have hα_pos : 0 < α_norm := by positivity
  set V_box : ℝ := (Measure.haar : Measure ↥A).real (A₀ : Set ↥A) * (2 * (N : ℝ)) ^ r
  have hV_pos : 0 < V_box := by positivity
  -- Step 3: construct the cutoff `L²(M)` function `Ψ` via `memLp_cutoff_coeff`.
  let B_N : Set E := {e : E | ∀ i : Fin r, |b.repr e i| ≤ N}
  have hBN_closed : IsClosed B_N := by
    have : B_N = ⋂ i : Fin r, {e : E | |b.repr e i| ≤ N} := by ext e; simp [B_N]
    rw [this]
    exact isClosed_iInter fun i =>
      isClosed_le (b.coord i).continuous_of_finiteDimensional.abs continuous_const
  let c_N : ℝ := Real.sqrt (α_norm * V_box)⁻¹
  have hcN_sq : c_N ^ 2 = (α_norm * V_box)⁻¹ := Real.sq_sqrt (by positivity)
  let η : M → ℝ := (H₀ ⁻¹' B_N).indicator 1
  have hη_meas : Measurable η :=
    measurable_one.indicator (hBN_closed.preimage hHcont).measurableSet
  have hfib_all : ∀ (x g : M), (∀ i : Fin r, |b.repr (H₀ g) i| ≤ M₀) →
      Integrable (fun a : ↥A => η ((a : M) * x) * η (g⁻¹ * ((a : M) * x))) Measure.haar ∧
      (2 * (N : ℝ) - M₀ - 1) ^ r * (Measure.haar : Measure ↥A).real (A₀ : Set ↥A) ≤
        ∫ a : ↥A, η ((a : M) * x) * η (g⁻¹ * ((a : M) * x)) ∂Measure.haar ∧
      ∫ a : ↥A, η ((a : M) * x) * η (g⁻¹ * ((a : M) * x)) ∂Measure.haar ≤
        (2 * (N : ℝ) + 1) ^ r * (Measure.haar : Measure ↥A).real (A₀ : Set ↥A) :=
    fun x g hg => lattice_box_fibre_integral hA H hHcont hker_open hker_compact b
      (fun k => (hΛ _).1 (hb_mem k)) (fun a => hb_int (H₀ a) ((hΛ _).2 ⟨a, rfl⟩)) hNM x g hg
  let Ψ : M → ℂ := fun x => (c_N : ℂ) * (η x : ℂ) * ⟪ω.ρ x v, v⟫_ℂ
  have hΨ_memLp : MemLp Ψ 2 (Measure.haar : Measure M) := by
    refine memLp_cutoff_coeff hA hcWtop hmW hχ (hL v v) (c_N := c_N)
      (C_fib := (2 * (N : ℝ) + 1) ^ r * (Measure.haar : Measure ↥A).real (A₀ : Set ↥A))
      (Real.sqrt_nonneg _)
      hη_meas (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) fun x => ?_
    have hg1 : ∀ i : Fin r, |b.repr (H₀ 1) i| ≤ M₀ := fun i => by
      simp only [H₀, map_one, toAdd_one, map_zero, zero_apply, abs_zero]; exact hM₀
    have hsq : (fun a : ↥A => η ((a : M) * x) ^ 2) =
        fun a : ↥A => η ((a : M) * x) * η (1⁻¹ * ((a : M) * x)) := funext fun a => by
      rw [inv_one, one_mul, sq]
    rw [hsq]
    exact ⟨(hfib_all x 1 hg1).1, (hfib_all x 1 hg1).2.2⟩
  -- Step 4: approximate `⟪ω(g) v, v⟫` by `⟪λ(g) φ, φ⟫` uniformly on `Q`.
  let φ : (leftRegular M).H := hΨ_memLp.toLp Ψ
  refine ⟨1, fun _ => φ, fun g hg => ?_⟩
  rw [Fin.sum_univ_one]
  change ‖⟪ω.ρ g v, v⟫_ℂ - ⟪(Measure.haar : Measure M).leftRegular ℂ ℂ 2 g φ, φ⟫_ℂ‖ < ε
  rw [inner_leftRegular_toLp hΨ_memLp g]
  set δ : ℝ := max |((2 * (N : ℝ) - M₀ - 1) / (2 * (N : ℝ))) ^ r - 1|
    |((2 * (N : ℝ) + 1) / (2 * (N : ℝ))) ^ r - 1|
  have hδ_lt : δ < ε / ‖v‖ ^ 2 := max_lt hrat1 hrat2
  have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) (le_max_left _ _)
  have h1_ratio_le : ∀ q : M ⧸ A,
      |1 - (∫ a : ↥A, η ((a : M) * Quotient.out q) *
        η (g⁻¹ * ((a : M) * Quotient.out q)) ∂Measure.haar) / V_box| ≤ δ := fun q => by
    obtain ⟨-, hlo, hhi⟩ := hfib_all (Quotient.out q) g (hQ_le g hg)
    have hlo' : ((2 * (N : ℝ) - M₀ - 1) / (2 * (N : ℝ))) ^ r ≤
        (∫ a : ↥A, η ((a : M) * Quotient.out q) *
          η (g⁻¹ * ((a : M) * Quotient.out q)) ∂Measure.haar) / V_box := by
      dsimp only [V_box]
      rw [div_pow, div_le_div_iff₀ (by positivity) hV_pos]
      have : (2 * (N : ℝ) - M₀ - 1) ^ r *
          ((Measure.haar : Measure ↥A).real (A₀ : Set ↥A) * (2 * (N : ℝ)) ^ r) =
          (2 * (N : ℝ) - M₀ - 1) ^ r * (Measure.haar : Measure ↥A).real (A₀ : Set ↥A) *
            (2 * (N : ℝ)) ^ r := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hlo (by positivity)
    have hhi' : (∫ a : ↥A, η ((a : M) * Quotient.out q) *
          η (g⁻¹ * ((a : M) * Quotient.out q)) ∂Measure.haar) / V_box ≤
        ((2 * (N : ℝ) + 1) / (2 * (N : ℝ))) ^ r := by
      dsimp only [V_box]
      rw [div_pow, div_le_div_iff₀ hV_pos (by positivity)]
      have : (2 * (N : ℝ) + 1) ^ r *
          ((Measure.haar : Measure ↥A).real (A₀ : Set ↥A) * (2 * (N : ℝ)) ^ r) =
          (2 * (N : ℝ) + 1) ^ r * (Measure.haar : Measure ↥A).real (A₀ : Set ↥A) *
            (2 * (N : ℝ)) ^ r := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hhi (by positivity)
    have ha1 : |((2 * (N : ℝ) - M₀ - 1) / (2 * (N : ℝ))) ^ r - 1| ≤ δ := le_max_left _ _
    have ha2 : |((2 * (N : ℝ) + 1) / (2 * (N : ℝ))) ^ r - 1| ≤ δ := le_max_right _ _
    rw [abs_le] at ha1 ha2 ⊢
    exact ⟨by linarith, by linarith⟩
  have hle := norm_coeff_sub_regCoeff_le hA hcW0 hcWtop hmW hχ hd₀ hL hv hdiagR hpol
    hV_pos hδ_nn hcN_sq hΨ_memLp h1_ratio_le
  calc ‖⟪ω.ρ g v, v⟫_ℂ - regCoeff Ψ g‖ ≤ δ * ‖v‖ ^ 2 := hle
    _ < (ε / ‖v‖ ^ 2) * ‖v‖ ^ 2 := mul_lt_mul_of_pos_right hδ_lt hv2
    _ = ε := div_mul_cancel₀ ε hv2.ne'

end Main

end GSpinGGP
