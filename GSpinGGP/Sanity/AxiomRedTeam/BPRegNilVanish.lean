/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CharpolyContinuous
import GSpinGGP.Foundations.PolynomialSplitsClosed
import GSpinGGP.Foundations.ValueGroup
import GSpinGGP.Sanity.AxiomRedTeam.BPJHatQuasiCharacter
import GSpinGGP.TraceFormula.LuoTransfer
import GSpinGGP.TraceFormula.OddFactorVanish

/-!
# Red-team checks of `bp_eq_3_4_6_gspin` (BP Astérisque 418, (3.4.6))

* **V for `f = 0` on every split odd space** (`bp_eq_3_4_6_gspin_zero_check`): axiom-free.
* **V in dimension `1` (`k = 0`)** (`bp_eq_3_4_6_gspin_dim_one_check`): `splitCartanGSpin Q w 0 =
  gspin Q`, so the Cartan-exclusion hypothesis forces `f = 0` (`g = 1`), and the conclusion holds
  axiom-free.
* **V when `NilReg = ∅`** (`sum_regNil_soSub_empty_check`): the empty `finsum` in
  `sum_regNil_orbitMeasure_fourier_soSub_eq_zero_of_not_splits` is `0` axiom-free.
* **Junk values** (`bp_eq_3_4_6_gspin_junk_zero_measure`): if no `IsOrbitMeasure` exists for any
  regular nilpotent orbit, `orbitMeasure` defaults to `0` and the sum is `0` axiom-free.
* **Non-vacuity in dimension `3` (`k = 1`)** (`splitOdd3_exists_nontrivial_hyps`,
  `splitOdd3_nilReg_nonempty`): on `U = Fin 3 → F` with `Q = splitOddForm 1 1` and split family
  `zvec 1`, there exists a nonzero test function `f ≠ 0` on `gspin Q` satisfying all hypotheses of
  `bp_eq_3_4_6_gspin` (supported on a compact clopen neighbourhood of an explicit regular elliptic
  element with charpoly `T (T² - ϖ)` for a uniformizer `ϖ`), and `NilReg (GSpin Q) (gspin Q)` is
  nonempty.
* **V and Sharpness on the nonabelian `𝔰𝔩₂` model** (`Sanity/NilpotentOrbit.lean`), proved without
  `bp_eq_3_4_6_gspin` or `hc_exists_isOrbitMeasure_isJHat`:
  - `sl2_regNil_orbitMeasure_fourier_eq_zero_elliptic` **(V)**: for every test function `f` on
    `𝔰𝔩₂(F)` vanishing off regular elliptic elements (`det Y ≠ 0 ∧ ¬ IsSquare (-det Y)`),
    `∫ f̂ dμ_{O_reg} = 0`;
  - `sl2_regNil_orbitMeasure_fourier_ne_zero_split` **(Sharpness, on the `𝔰𝔩₂` model)**: without
    the exclusion of the split Cartan the analogous conclusion on `𝔰𝔩₂` fails — there is a test function `f` supported inside `𝔰𝔩₂_reg(F)` around the
    split Cartan element `H` with `∫ f̂ dμ_{O_reg} ≠ 0`.

Not covered: explicit computation of `∫ f̂ dμ_O` for `k ≥ 2` (`dim U ≥ 5`). The `𝔰𝔩₂` lemmas are
statements about the model `(GL₂, 𝔰𝔩₂)`, not instances of the axiom on a `gspin Q`. No instance of
`gspin Q` with an existing orbit measure of a regular nilpotent orbit is exhibited here, so
non-vacuity of the conclusion (a nonzero `orbitMeasure`) is not covered; nor is the converse
"regular with split characteristic polynomial ⇒ conjugate into `splitCartanGSpin`".
`splitOdd3_nilReg_nonempty` uses `jantzen_regularNil_partition` (and the theorem
`jantzen_finrank_soCentMat_ge`).
-/

open MeasureTheory Topology Filter Module Polynomial GSpinGGP GSpinGGP.Sanity
  GSpinGGP.Sanity.NilpotentOrbit
open scoped Matrix

noncomputable section

namespace GSpinGGP.AxiomRedTeam

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## 1. `f = 0`, dimension `1` (`k = 0`), empty `NilReg`, and junk `orbitMeasure = 0` (V) -/

/-- **(V) Conclusion of `bp_eq_3_4_6_gspin` for `f = 0`**, proved without `bp_eq_3_4_6_gspin`. -/
theorem bp_eq_3_4_6_gspin_zero_check (ψ : NontrivialAddChar F)
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {Q : QuadraticForm F U} :
    ∑ᶠ O ∈ NilReg (GSpin Q) (gspin Q),
      ∫ X, fourierLie (gspin Q) (cliffTraceBilin Q) ψ (0 : ↥(gspin Q) → ℂ) X
        ∂(orbitMeasure (GSpin Q) (gspin Q) (cliffTraceBilin Q) ψ O) = 0 := by
  have hfour : ∀ X : ↥(gspin Q),
      fourierLie (gspin Q) (cliffTraceBilin Q) ψ (0 : ↥(gspin Q) → ℂ) X = 0 := fun X => by
    unfold fourierLie fourierWRT
    simp
  simp [hfour]

/-- **(V) Degenerate case `k = 0` (`dim U = 1`)**: `splitCartanGSpin Q w 0 = gspin Q`, so `hsupp`
forces `f = 0`, and the conclusion of `bp_eq_3_4_6_gspin` holds without the axiom. -/
theorem bp_eq_3_4_6_gspin_dim_one_check (ψ : NontrivialAddChar F)
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {Q : QuadraticForm F U} {w : ℤ → U} {ν : F} (hν : ν ≠ 0) (hw : IsSplitFamily Q w ν 0)
    (hdim : finrank F U = 1) (f : ↥(gspin Q) → ℂ)
    (hsupp : ∀ Y : ↥(gspin Q), f Y ≠ 0 →
      IsRegularSS (gspin Q) (Y : CliffordAlgebra Q) ∧
      ∀ g ∈ GSpin Q, (g : CliffordAlgebra Q) * (Y : CliffordAlgebra Q) *
        (↑g⁻¹ : CliffordAlgebra Q) ∉ splitCartanGSpin Q w 0) :
    ∑ᶠ O ∈ NilReg (GSpin Q) (gspin Q),
      ∫ X, fourierLie (gspin Q) (cliffTraceBilin Q) ψ f X
        ∂(orbitMeasure (GSpin Q) (gspin Q) (cliffTraceBilin Q) ψ O) = 0 := by
  have hf0 : f = 0 := by
    funext Y
    by_contra hne
    have hnot := (hsupp Y hne).2 1 (GSpin Q).one_mem
    have hmem : (Y : CliffordAlgebra Q) ∈ splitCartanGSpin Q w 0 := by
      rw [splitCartanGSpin_zero_eq_gspin hν hw hdim]
      exact Y.property
    exact hnot (by simpa using hmem)
  rw [hf0]
  exact bp_eq_3_4_6_gspin_zero_check ψ

/-- **(V) Empty `NilReg` on `soSub Q`**: holds axiom-free. -/
theorem sum_regNil_soSub_empty_check (ψ : NontrivialAddChar F)
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {Q : QuadraticForm F U} (hempty : NilReg (GSpin Q) (soSub Q) = ∅)
    (f : ↥(soSub Q) → ℂ) :
    ∑ᶠ O ∈ NilReg (GSpin Q) (soSub Q),
      ∫ X, fourierLie (soSub Q) (cliffTraceBilin Q) ψ f X
        ∂(orbitMeasure (GSpin Q) (soSub Q) (cliffTraceBilin Q) ψ O) = 0 := by
  simp [hempty]

/-- **Junk values**: if no `IsOrbitMeasure` exists for any regular nilpotent orbit, `orbitMeasure`
defaults to `0` and the conclusion of `bp_eq_3_4_6_gspin` holds axiom-free. -/
theorem bp_eq_3_4_6_gspin_junk_zero_measure (ψ : NontrivialAddChar F)
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {Q : QuadraticForm F U} (f : ↥(gspin Q) → ℂ)
    (hnone : ∀ O ∈ NilReg (GSpin Q) (gspin Q),
      ¬ ∃ μ, IsOrbitMeasure (GSpin Q) (gspin Q) (cliffTraceBilin Q) ψ O μ) :
    ∑ᶠ O ∈ NilReg (GSpin Q) (gspin Q),
      ∫ X, fourierLie (gspin Q) (cliffTraceBilin Q) ψ f X
        ∂(orbitMeasure (GSpin Q) (gspin Q) (cliffTraceBilin Q) ψ O) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun O => ?_
  by_cases hO : O ∈ NilReg (GSpin Q) (gspin Q)
  · simp [hO, orbitMeasure, hnone O hO]
  · simp [hO]

/-! ## 2. Non-vacuity in dimension `3` (`k = 1`, `splitOddForm 1 1`) -/

/-- A `p`-adic field admits a nonzero non-square (any uniformizer). -/
theorem exists_not_isSquare_padic : ∃ ϖ : F, ϖ ≠ 0 ∧ ¬ IsSquare ϖ := by
  obtain ⟨ϖ, h0, h1, hmax⟩ := exists_norm_lt_one_isGreatest (F := F)
  refine ⟨ϖ, norm_pos_iff.mp h0, ?_⟩
  rintro ⟨t, rfl⟩
  exact norm_sq_ne_of_uniformizer h0 h1 hmax t (by rw [norm_mul, sq])

/-- `zvec 1` is a split family for `splitOddForm 1 1` (`dim = 3`, `k = 1`, `ν = 1`). -/
theorem isSplitFamily_splitOdd3 :
    IsSplitFamily (splitOddForm 1 (1 : F)) (zvec 1) 1 1 := by
  intro i j hi hj
  exact bform_splitOddForm_zvec 1 (1 : F) hi hj

/-- In dimension `3` with `Q = splitOddForm 1 1`, the standard basis matrix of any `b`-skew
endomorphism `M` has the form `!![a, b, 0; c, 0, -b; 0, -c, -a]`, hence has characteristic
polynomial `T (T² - (a² + 2bc))`. -/
private theorem charpoly_skew_splitOdd3 (M : Module.End F (Fin 3 → F))
    (hsk : ∀ u w, bform (splitOddForm 1 (1 : F)) (M u) w =
      -bform (splitOddForm 1 (1 : F)) u (M w)) :
    let A := LinearMap.toMatrix' M
    (A 0 2 = 0 ∧ A 1 1 = 0 ∧ A 2 0 = 0 ∧ A 1 2 = -A 0 1 ∧ A 2 1 = -A 1 0 ∧ A 2 2 = -A 0 0) ∧
    M.charpoly = Polynomial.X * (Polynomial.X ^ 2 -
      Polynomial.C (A 0 0 ^ 2 + 2 * A 0 1 * A 1 0)) := by
  intro A
  have hent : ∀ i j : Fin 3, A (Fin.rev i) j = -A (Fin.rev j) i := by
    intro i j
    have h := hsk (Pi.single j 1) (Pi.single i 1)
    rw [bform_splitOddForm_single, bform_comm, bform_splitOddForm_single] at h
    simpa [A, LinearMap.toMatrix'_apply] using h
  have h02 : A 0 2 = 0 := by
    have h := hent 2 2
    change A 0 2 = -A 0 2 at h
    have : 2 * A 0 2 = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have h11 : A 1 1 = 0 := by
    have h := hent 1 1
    change A 1 1 = -A 1 1 at h
    have : 2 * A 1 1 = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have h20 : A 2 0 = 0 := by
    have h := hent 0 0
    change A 2 0 = -A 2 0 at h
    have : 2 * A 2 0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  have h12 : A 1 2 = -A 0 1 := hent 1 2
  have h21 : A 2 1 = -A 1 0 := hent 0 1
  have h22 : A 2 2 = -A 0 0 := hent 0 2
  refine ⟨⟨h02, h11, h20, h12, h21, h22⟩, ?_⟩
  have hMA : M.charpoly = A.charpoly := by
    rw [← Matrix.charpoly_toLin' A, Matrix.toLin'_toMatrix']
  rw [hMA]
  unfold Matrix.charpoly Matrix.charmatrix
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply,
    h02, h11, h20, h12, h21, h22, map_zero, map_neg, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

/-- In dimension `3` with `Q = splitOddForm 1 1`, every `Y ∈ gspin Q` whose `adV Q Y` has a
non-split characteristic polynomial is automatically regular semisimple in `gspin Q`. -/
theorem isRegularSS_splitOdd3_of_not_splits {Y : CliffordAlgebra (splitOddForm 1 (1 : F))}
    (hY : Y ∈ gspin (splitOddForm 1 (1 : F)))
    (hns : ¬ (adV (splitOddForm 1 (1 : F)) Y).charpoly.Splits) :
    IsRegularSS (gspin (splitOddForm 1 (1 : F))) Y := by
  let Q := splitOddForm 1 (1 : F)
  have hQ : IsNondeg Q := isNondeg_splitOddForm 1 one_ne_zero
  obtain ⟨⟨hA02, hA11, hA20, hA12, hA21, hA22⟩, hcp⟩ :=
    charpoly_skew_splitOdd3 (adV Q Y) (bform_adV hY)
  set A := LinearMap.toMatrix' (adV Q Y)
  set d : F := A 0 0 ^ 2 + 2 * A 0 1 * A 1 0
  have hd0 : d ≠ 0 := by
    intro hd
    apply hns
    rw [hcp, hd, map_zero, sub_zero]
    exact Polynomial.Splits.X.mul (Polynomial.Splits.X.pow 2)
  have hp_sqf : Squarefree (adV Q Y).charpoly := by
    rw [hcp]
    set p : Polynomial F := Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C d)
    refine Polynomial.Separable.squarefree ?_
    have hderiv : Polynomial.derivative p =
        Polynomial.C (3 : F) * Polynomial.X ^ 2 - Polynomial.C d := by
      have : p = Polynomial.X ^ 3 - Polynomial.C d * Polynomial.X := by
        simp only [p]; ring
      rw [this, Polynomial.derivative_sub, Polynomial.derivative_pow,
        Polynomial.derivative_C_mul_X]
      simp [map_ofNat]
    change IsCoprime p (Polynomial.derivative p)
    rw [hderiv]
    refine ⟨Polynomial.C (-(9 : F) / (2 * d ^ 2)) * Polynomial.X,
      Polynomial.C ((3 : F) / (2 * d ^ 2)) * Polynomial.X ^ 2 - Polynomial.C d⁻¹, ?_⟩
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    calc Polynomial.C (-(9 : F) / (2 * d ^ 2)) * Polynomial.X *
            (Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C d)) +
          (Polynomial.C ((3 : F) / (2 * d ^ 2)) * Polynomial.X ^ 2 - Polynomial.C d⁻¹) *
            (Polynomial.C (3 : F) * Polynomial.X ^ 2 - Polynomial.C d)
        = Polynomial.C (-(9 : F) / (2 * d ^ 2) + 3 / (2 * d ^ 2) * 3) * Polynomial.X ^ 4 +
            Polynomial.C (-(-(9 : F) / (2 * d ^ 2) * d) - 3 / (2 * d ^ 2) * d - d⁻¹ * 3) *
              Polynomial.X ^ 2 + Polynomial.C (d⁻¹ * d) := by
          simp only [map_sub, map_add, map_neg, map_mul, map_ofNat]
          ring
      _ = 1 := by
          have c4 : -(9 : F) / (2 * d ^ 2) + 3 / (2 * d ^ 2) * 3 = 0 := by field_simp; ring
          have c2 : -(-(9 : F) / (2 * d ^ 2) * d) - 3 / (2 * d ^ 2) * d - d⁻¹ * 3 = 0 := by
            field_simp; ring
          have c0 : d⁻¹ * d = 1 := by field_simp
          rw [c4, c2, c0, map_zero, map_one, zero_mul, zero_mul, zero_add, zero_add]
  have had_ss : (adV Q Y).IsSemisimple :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp_sqf (LinearMap.aeval_self_charpoly _)
  refine ⟨isSS_of_isSemisimple_adV hQ hY had_ss, isLieAbelian_iff_forall_commute.mpr ?_⟩
  -- Every `Z ∈ lieCentralizer (gspin Q) Y` has `adV Q Z` a scalar multiple of `adV Q Y`
  have hprop : ∀ Z ∈ lieCentralizer (gspin Q) Y, ∃ r : F, adV Q Z = r • adV Q Y := by
    intro Z hZ
    obtain ⟨hZg, hZY⟩ := mem_lieCentralizer.mp hZ
    have hcomm : adV Q Y * adV Q Z = adV Q Z * adV Q Y :=
      adV_commute_of_commute hY hZg hZY.symm
    obtain ⟨⟨hB02, hB11, hB20, hB12, hB21, hB22⟩, -⟩ :=
      charpoly_skew_splitOdd3 (adV Q Z) (bform_adV hZg)
    set B := LinearMap.toMatrix' (adV Q Z)
    have hAB : A * B = B * A := by
      rw [← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_mul, hcomm]
    have h00 : (∑ j : Fin 3, A 0 j * B j 0) = ∑ j : Fin 3, B 0 j * A j 0 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hAB 0) 0
    have h01 : (∑ j : Fin 3, A 0 j * B j 1) = ∑ j : Fin 3, B 0 j * A j 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hAB 0) 1
    have h10 : (∑ j : Fin 3, A 1 j * B j 0) = ∑ j : Fin 3, B 1 j * A j 0 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hAB 1) 0
    simp only [Fin.sum_univ_three, hA02, hA11, hA20, hA12, hA21,
      hB02, hB11, hB20, hB12, hB21] at h00 h01 h10
    have e1 : A 0 1 * B 1 0 = B 0 1 * A 1 0 := by linear_combination h00
    have e2 : A 0 0 * B 0 1 = B 0 0 * A 0 1 := by linear_combination h01
    have e3 : A 1 0 * B 0 0 = B 1 0 * A 0 0 := by linear_combination h10
    have mk_eq : ∀ r : F, B 0 0 = r * A 0 0 → B 0 1 = r * A 0 1 → B 1 0 = r * A 1 0 →
        adV Q Z = r • adV Q Y := by
      intro r hr0 hr1 hr2
      apply LinearMap.toMatrix'.injective
      rw [map_smul]
      change B = r • A
      ext i j
      match i, j with
      | 0, 0 => exact hr0
      | 0, 1 => exact hr1
      | 0, 2 => simp [hA02, hB02]
      | 1, 0 => exact hr2
      | 1, 1 => simp [hA11, hB11]
      | 1, 2 => simp [hA12, hB12, hr1]
      | 2, 0 => simp [hA20, hB20]
      | 2, 1 => simp [hA21, hB21, hr2]
      | 2, 2 => simp [hA22, hB22, hr0]
    by_cases ha : A 0 0 ≠ 0
    · refine ⟨B 0 0 / A 0 0, mk_eq _ (by rw [div_mul_cancel₀ _ ha]) ?_ ?_⟩
      · rw [div_mul_eq_mul_div, ← e2, mul_div_cancel_left₀ _ ha]
      · rw [div_mul_eq_mul_div, mul_comm (B 0 0), e3, mul_div_cancel_right₀ _ ha]
    · push Not at ha
      by_cases hb : A 0 1 ≠ 0
      · have hB00 : B 0 0 = 0 := by
          rw [ha, zero_mul] at e2; exact (mul_eq_zero.mp e2.symm).resolve_right hb
        refine ⟨B 0 1 / A 0 1, mk_eq _ (by simp [ha, hB00]) (by rw [div_mul_cancel₀ _ hb]) ?_⟩
        rw [div_mul_eq_mul_div, ← e1, mul_div_cancel_left₀ _ hb]
      · push Not at hb
        exfalso; apply hd0; simp [d, ha, hb]
  intro Z₁ hZ₁ Z₂ hZ₂
  obtain ⟨r₁, hr₁⟩ := hprop Z₁ hZ₁
  obtain ⟨r₂, hr₂⟩ := hprop Z₂ hZ₂
  have hZ₁g : Z₁ ∈ gspin Q := (mem_lieCentralizer.mp hZ₁).1
  have hZ₂g : Z₂ ∈ gspin Q := (mem_lieCentralizer.mp hZ₂).1
  have hcomm_adV : adV Q (Z₁ * Z₂ - Z₂ * Z₁) = 0 := by
    rw [adV_commutator hZ₁g hZ₂g, hr₁, hr₂, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, smul_comm, sub_self]
  have hmem : Z₁ * Z₂ - Z₂ * Z₁ ∈ soSub Q :=
    ⟨(gspin Q).lie_mem hZ₁g hZ₂g, cliffTrace_commutator Q Z₁ Z₂⟩
  obtain ⟨s, hs⟩ := eq_algebraMap_of_adV_eq_zero hQ hmem.1 hcomm_adV
  have hs0 : s = 0 := eq_zero_of_algebraMap_mem_soSub (hs ▸ hmem)
  rw [hs0, map_zero] at hs
  exact sub_eq_zero.mp hs

/-- **Non-vacuity in dimension `3` (`k = 1`)**: `NilReg (GSpin Q) (gspin Q)` is nonempty for
`Q = splitOddForm 1 1`. -/
theorem splitOdd3_nilReg_nonempty :
    (NilReg (GSpin (splitOddForm 1 (1 : F))) (gspin (splitOddForm 1 (1 : F)))).Nonempty := by
  have hQ : IsNondeg (splitOddForm 1 (1 : F)) := isNondeg_splitOddForm 1 one_ne_zero
  refine (nilReg_nonempty_iff_quasiSplit (splitOddForm 1 (1 : F)) hQ).mpr ?_
  have hsp : IsSplitQF (splitOddForm 1 (1 : F)) := isSplitQF_splitOddForm 1 one_ne_zero
  unfold IsSplitQF at hsp
  unfold IsQuasiSplitQF
  omega

/-- **Non-vacuity in dimension `3` (`k = 1`)**: all hypotheses of `bp_eq_3_4_6_gspin` hold on
`U = Fin 3 → F`, `Q = splitOddForm 1 1`, `w = zvec 1` for a **nonzero** test function `f ≠ 0`. -/
theorem splitOdd3_exists_nontrivial_hyps :
    ∃ f : ↥(gspin (splitOddForm 1 (1 : F))) → ℂ,
      f ≠ 0 ∧ IsTestFn f ∧
      ∀ Y : ↥(gspin (splitOddForm 1 (1 : F))), f Y ≠ 0 →
        IsRegularSS (gspin (splitOddForm 1 (1 : F)))
          (Y : CliffordAlgebra (splitOddForm 1 (1 : F))) ∧
        ∀ g ∈ GSpin (splitOddForm 1 (1 : F)),
          (g : CliffordAlgebra (splitOddForm 1 (1 : F))) *
            (Y : CliffordAlgebra (splitOddForm 1 (1 : F))) *
            (↑g⁻¹ : CliffordAlgebra (splitOddForm 1 (1 : F))) ∉
              splitCartanGSpin (splitOddForm 1 (1 : F)) (zvec 1) 1 := by
  let Q := splitOddForm 1 (1 : F)
  have hQ : IsNondeg Q := isNondeg_splitOddForm 1 one_ne_zero
  have hdim : finrank F (Fin 3 → F) = 2 * 1 + 1 := by simp
  obtain ⟨ϖ, hϖ0, hϖns⟩ := exists_not_isSquare_padic (F := F)
  -- Explicit `b`-skew matrix with charpoly `T (T² - ϖ)`
  let M : Module.End F (Fin 3 → F) :=
    Matrix.toLin' !![(0 : F), (2 : F)⁻¹ * ϖ, 0; 1, 0, -((2 : F)⁻¹ * ϖ); 0, -1, 0]
  have hMsk : ∀ u w, bform Q (M u) w = -bform Q u (M w) := by
    intro u w
    rw [bform_splitOddForm, bform_splitOddForm]
    change (∑ i : Fin 3, M u i * ∑ j : Fin 3, splitOddMatrix 1 (1 : F) i j * w j) =
      -(∑ i : Fin 3, u i * ∑ j : Fin 3, splitOddMatrix 1 (1 : F) i j * M w j)
    have hM0 : ∀ v : Fin 3 → F, M v 0 = (2 : F)⁻¹ * ϖ * v 1 := fun v => by
      simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hM1 : ∀ v : Fin 3 → F, M v 1 = v 0 - (2 : F)⁻¹ * ϖ * v 2 := fun v => by
      simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hM2 : ∀ v : Fin 3 → F, M v 2 = -v 1 := fun v => by
      simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, splitOddMatrix, hM0, hM1, hM2]
    norm_num
    ring
  obtain ⟨Y₀, hY₀g, hY₀ad⟩ := exists_mem_gspin_adV_eq hQ M hMsk
  have hY₀ns : ¬ (adV Q Y₀).charpoly.Splits := by
    rw [hY₀ad]
    obtain ⟨-, hcp⟩ := charpoly_skew_splitOdd3 M hMsk
    have hmat : LinearMap.toMatrix' M =
        !![(0 : F), (2 : F)⁻¹ * ϖ, 0; 1, 0, -((2 : F)⁻¹ * ϖ); 0, -1, 0] := by
      simp [M]
    rw [hmat] at hcp
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] at hcp
    have hd : (0 : F) ^ 2 + 2 * ((2 : F)⁻¹ * ϖ) * 1 = ϖ := by field_simp; ring
    rw [hd] at hcp
    intro hsp
    rw [hcp] at hsp
    have hq : (Polynomial.X ^ 2 - Polynomial.C ϖ).Splits :=
      hsp.of_dvd (mul_ne_zero Polynomial.X_ne_zero
        (Polynomial.monic_X_pow_sub_C ϖ two_ne_zero).ne_zero) (dvd_mul_left _ _)
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C ϖ).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X_pow_sub_C ϖ two_ne_zero).ne_zero,
        Polynomial.natDegree_X_pow_sub_C]
      decide
    obtain ⟨r, hr⟩ := hq.exists_eval_eq_zero hdeg
    apply hϖns
    refine ⟨r, ?_⟩
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero, sq] at hr
    exact hr.symm
  -- `{Y : ↥(gspin Q) | ¬ (adV Q Y).charpoly.Splits}` is open
  haveI := isModuleTopology_lieSubalgebra (gspin Q)
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology (gspin Q)
  haveI : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have hopen : IsOpen {Y : ↥(gspin Q) | ¬ (adV Q (Y : CliffordAlgebra Q)).charpoly.Splits} := by
    suffices hc : IsClosed {Y : ↥(gspin Q) | (adV Q (Y : CliffordAlgebra Q)).charpoly.Splits} from
      hc.isOpen_compl
    refine isClosed_setOf_splits (fun Y => LinearMap.charpoly_monic _)
      (fun Y => LinearMap.charpoly_natDegree _) fun m => ?_
    exact continuous_charpoly_coeff_of_continuous LinearMap.id Function.injective_id
      (fun Y : ↥(gspin Q) => adV Q (Y : CliffordAlgebra Q))
      (fun v => (IsModuleTopology.continuous_of_linearMap
        ((LinearMap.applyₗ v).comp (adV Q))).comp continuous_subtypeVal) m
  -- Pick a compact clopen `K` containing `⟨Y₀, hY₀g⟩` inside this open set
  let y₀ : ↥(gspin Q) := ⟨Y₀, hY₀g⟩
  obtain ⟨K, hKc, hKo, hy₀K, hKsub⟩ := exists_isCompact_isClopen_between
    (isCompact_singleton (x := y₀)) hopen (Set.singleton_subset_iff.mpr hY₀ns)
  refine ⟨K.indicator 1, ?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 y₀
    simp [Set.indicator_of_mem (hy₀K rfl)] at this
  · refine ⟨?_, ?_⟩
    · rw [← LocallyConstant.coe_charFn ℂ hKo]
      exact (LocallyConstant.charFn ℂ hKo).isLocallyConstant
    · exact HasCompactSupport.intro hKc fun Y hY => by simp [hY]
  · intro Y hYf
    have hYK : Y ∈ K := by
      by_contra hnot
      exact hYf (by simp [hnot])
    have hnsY : ¬ (adV Q (Y : CliffordAlgebra Q)).charpoly.Splits := hKsub hYK
    exact ⟨isRegularSS_splitOdd3_of_not_splits Y.property hnsY,
      not_mem_splitCartanGSpin_conj_of_not_splits_charpoly one_ne_zero
        (isSplitFamily_splitOdd3 (F := F)) hdim Y.property hnsY⟩

/-! ## 3. Nonabelian `𝔰𝔩₂` model: (V) elliptic vanishing and (Sharpness) split non-vanishing -/

private theorem sl2_exists_isJHat_regOrbit (ψ : NontrivialAddChar F) :
    ∃ j, IsJHat (GL2 F) sl2 trForm ψ regOrbit j := by
  by_contra hnot
  have h0 : jHat (GL2 F) sl2 trForm ψ regOrbit ((1 : F) • H) = 0 := by simp [jHat, hnot]
  rw [jHat_regOrbit_split ψ one_ne_zero, mul_one] at h0
  have hpos : (0 : ℝ) < 2 / absF (2 : F) := div_pos two_pos (absF_pos two_ne_zero)
  exact hpos.ne' (Complex.ofReal_eq_zero.mp h0)

private theorem sl2_integral_fourierLie_regOrbit (ψ : NontrivialAddChar F)
    (f : ↥(sl2 : LieSubalgebra F (M2 F)) → ℂ) (hf : IsTestFn f) :
    ∫ X, fourierLie (sl2 : LieSubalgebra F (M2 F)) trForm ψ f X
        ∂(orbitMeasure (GL2 F) sl2 trForm ψ regOrbit) =
      ∫ Y, f Y * jHat (GL2 F) sl2 trForm ψ regOrbit (Y : M2 F)
        ∂(selfDualHaar (sl2 : LieSubalgebra F (M2 F)) trForm ψ) := by
  have hex := sl2_exists_isJHat_regOrbit (F := F) ψ
  rw [hex.choose_spec.2.2 f hf]
  refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
  dsimp only
  have hj : jHat (GL2 F) sl2 trForm ψ regOrbit (Y : M2 F) = hex.choose Y := by
    unfold jHat
    simp only [hex, Y.property, ↓reduceDIte]
  rw [hj]

/-- **(V) Elliptic vanishing on the nonabelian `𝔰𝔩₂` model**, proved without `bp_eq_3_4_6_gspin`
or `hc_exists_isOrbitMeasure_isJHat`: for every test function `f` on `𝔰𝔩₂(F)` vanishing off
regular elliptic elements (`det Y ≠ 0 ∧ ¬ IsSquare (-det Y)`), `∫ f̂ dμ_{O_reg} = 0`. -/
theorem sl2_regNil_orbitMeasure_fourier_eq_zero_elliptic (ψ : NontrivialAddChar F)
    (f : ↥(sl2 : LieSubalgebra F (M2 F)) → ℂ) (hf : IsTestFn f)
    (hsupp : ∀ Y : ↥(sl2 : LieSubalgebra F (M2 F)), f Y ≠ 0 →
      (Y : M2 F).det ≠ 0 ∧ ¬ IsSquare (-(Y : M2 F).det)) :
    ∫ X, fourierLie (sl2 : LieSubalgebra F (M2 F)) trForm ψ f X
      ∂(orbitMeasure (GL2 F) sl2 trForm ψ regOrbit) = 0 := by
  rw [sl2_integral_fourierLie_regOrbit ψ f hf]
  have hzero : ∀ Y : ↥(sl2 : LieSubalgebra F (M2 F)),
      f Y * jHat (GL2 F) sl2 trForm ψ regOrbit (Y : M2 F) = 0 := by
    intro Y
    by_cases hfY : f Y = 0
    · rw [hfY, zero_mul]
    · obtain ⟨hdet, hnsq⟩ := hsupp Y hfY
      rw [(sl2_jHat_regOrbit_eq ψ Y hdet).2 hnsq, mul_zero]
  simp [hzero]

/-- **(Sharpness) Split Cartan exclusion is necessary on `𝔰𝔩₂`**: there exists a test function `f`
supported inside `𝔰𝔩₂_reg(F)` around the split Cartan element `H` with `∫ f̂ dμ_{O_reg} ≠ 0`, proved
without `bp_eq_3_4_6_gspin` or `hc_exists_isOrbitMeasure_isJHat`. -/
theorem sl2_regNil_orbitMeasure_fourier_ne_zero_split (ψ : NontrivialAddChar F) :
    ∃ f : ↥(sl2 : LieSubalgebra F (M2 F)) → ℂ,
      IsTestFn f ∧
      (∀ Y : ↥(sl2 : LieSubalgebra F (M2 F)), f Y ≠ 0 → IsRegularSS sl2 (Y : M2 F)) ∧
      ∫ X, fourierLie (sl2 : LieSubalgebra F (M2 F)) trForm ψ f X
        ∂(orbitMeasure (GL2 F) sl2 trForm ψ regOrbit) ≠ 0 := by
  obtain ⟨_, _, _, _, _⟩ := lieSubalgebra_topology (sl2 : LieSubalgebra F (M2 F))
  haveI := t2Space_of_moduleTopology F (M2 F)
  haveI := isTopologicalAddGroup_lieSubalgebra (sl2 : LieSubalgebra F (M2 F))
  have hsd := isSelfDual_selfDualHaar_of_nondegenerate (sl2 : LieSubalgebra F (M2 F))
    sl2_restrictForm_nondegenerate ψ
  haveI := hsd.1
  have hHdet : (sH.val : M2 F).det ≠ 0 := by
    change H.det ≠ 0
    simp [H, Matrix.det_fin_two]
  have hHr : IsRegularSS sl2 (sH.val : M2 F) := (sl2_isRegularSS_iff_det_ne_zero sH).mpr hHdet
  have hHval : jHat (GL2 F) sl2 trForm ψ regOrbit (sH.val : M2 F) =
      ((2 / absF (2 : F) : ℝ) : ℂ) := by
    have h1 := jHat_regOrbit_split (F := F) ψ one_ne_zero
    simpa [sH] using h1
  obtain ⟨U, hU, hUeq⟩ := (sl2_jHat_regOrbit_locallyConstant ψ sH hHr).exists_mem
  obtain ⟨V, hVU, hVopen, hHV⟩ := mem_nhds_iff.mp hU
  have hregOpen : IsOpen {Y : ↥(sl2 : LieSubalgebra F (M2 F)) | IsRegularSS sl2 (Y : M2 F)} :=
    sl2_isOpen_regularSet
  obtain ⟨K, hKc, hKo, hHK, hKsub⟩ := exists_isCompact_isClopen_between
    (isCompact_singleton (x := (sH : ↥(sl2 : LieSubalgebra F (M2 F)))))
    (hVopen.inter hregOpen) (Set.singleton_subset_iff.mpr ⟨hHV, hHr⟩)
  let f : ↥(sl2 : LieSubalgebra F (M2 F)) → ℂ := K.indicator 1
  have hf : IsTestFn f := by
    refine ⟨?_, HasCompactSupport.intro hKc fun Y hY => by simp [f, hY]⟩
    change IsLocallyConstant (K.indicator 1)
    rw [← LocallyConstant.coe_charFn ℂ hKo]
    exact (LocallyConstant.charFn ℂ hKo).isLocallyConstant
  refine ⟨f, hf, ?_, ?_⟩
  · intro Y hYf
    have hYK : Y ∈ K := by
      by_contra hnot; exact hYf (by simp [f, hnot])
    exact (hKsub hYK).2
  · rw [sl2_integral_fourierLie_regOrbit ψ f hf]
    have heq : (fun Y : ↥(sl2 : LieSubalgebra F (M2 F)) =>
        f Y * jHat (GL2 F) sl2 trForm ψ regOrbit (Y : M2 F)) =
        K.indicator (fun _ => ((2 / absF (2 : F) : ℝ) : ℂ)) := by
      funext Y
      by_cases hYK : Y ∈ K
      · simp only [f, hYK, Set.indicator_of_mem, Pi.one_apply, one_mul]
        rw [hUeq Y (hVU (hKsub hYK).1), hHval]
      · simp [f, hYK]
    rw [heq, integral_indicator hKo.isOpen.measurableSet, setIntegral_const, Complex.real_smul]
    have hpos1 : 0 < (selfDualHaar (sl2 : LieSubalgebra F (M2 F)) trForm ψ).real K :=
      ENNReal.toReal_pos
        (hKo.isOpen.measure_pos _ ⟨sH, hHK rfl⟩).ne'
        hKc.measure_lt_top.ne
    have hpos2 : (0 : ℝ) < 2 / absF (2 : F) := div_pos two_pos (absF_pos two_ne_zero)
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos1.ne') (Complex.ofReal_ne_zero.mpr hpos2.ne')

end GSpinGGP.AxiomRedTeam
