/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.LiftLie
import GSpinGGP.TraceFormula.ExpIntertwine
import GSpinGGP.GGP.ContractionWeight
import GSpinGGP.Foundations.ExpFiltration

/-!
# Steps towards the strong cuspidality of `f_ω` (Waldspurger 2010 §8.2)

`isLieScusp_liftLie` is reduced (`isLieScusp_liftLie_of_integral_eq_zero`) to
`∫_{𝔲(F)} f_ω(X + N) dN = 0` for every proper parabolic `P = MU` and every `X ∈ ω ∩ 𝔭⁰(F)`.  This
file proves steps of Waldspurger's argument (2010, §8.2, p. 47) for it; the integral is computed in
`TraceFormula/LieScuspIntegral.lean`.

* `mem_wtFil_zero_of_mem_lieFlagStab`: `𝔭⁰_F ⊆ C(V)_{≥0}`, the Lie-algebra form of "the parabolic
  subalgebra has weight `≥ 0`" (the counterpart of `mem_wtFil_one_of_mem_lieFlagUnip`).
* `exists_contract_lieFlag`, `GGPData.exists_tendsto_conj_liePar`: a cocharacter of the centre of
  the Levi subgroup, lifted to `T ∈ G(F)`, contracts `𝔲` (`T^k N T^{-k} → 0`) and
  `T^k X T^{-k}` converges for every `X ∈ 𝔭⁰` (to the Levi component of `X`).
* `GGPData.IsLieDescentNbhd.add_lieUnip_mem_iff` (**all-or-nothing fibres**): for a descent
  neighbourhood `ω` (open, closed, `G(F)`-invariant), `X ∈ 𝔭⁰` and `N ∈ 𝔲`:
  `X + N ∈ ω ↔ X ∈ ω`.  So `X + 𝔲(F)` meets `ω` only if it lies in `ω`: both points have the same
  limit under conjugation by `T^k`.
* `GGPData.mem_parabolicP_of_expA`, `GGPData.inv_mul_mem_parabolicU_of_expA`: for `X ∈ 𝔭⁰`,
  `N ∈ 𝔲` and `g, g' ∈ G(F)` with values `e^X`, `e^{X+N}`: `g ∈ P(F)` and `g⁻¹ g' ∈ U(F)`.  The
  weight `≥ 0` part of `C(W) × C(V)` is a closed subalgebra containing `𝔭⁰`, with the weight `≥ 1`
  part as an ideal containing `𝔲`; exponential series converge wherever `e^X ≠ 0`
  (`expA_sub_expA_mem_of_ne_zero`), and an element of `GSpin` with `g − 1` of weight `≥ 1` lies in
  `N_F` (`mem_flagUnip_of_sub_one_mem_wtFil`).  No smallness of `X` is needed.
* `GGPData.inv_mul_expA_increment_mem`: for `u(N) = e^{−X} e^{X+N}` and `M ∈ 𝔲` of weight `≥ k`,
  `u(N + M) − u(N) − (u(M) − 1)` has weight `≥ k + 1` (second differences of `exp` raise the
  filtration, `expA_second_diff_mem_of_filtration`): the triangularity of the change of variables
  `N ↦ u(N)` for the weight filtration of `𝔲`; `GGPData.inv_mul_expA_smul_mem`: `M ↦ u(M) − 1`
  is homogeneous modulo higher weight; `GGPData.inv_mul_expA_sub_one_mem`: `u(M) − 1` has the
  weight of `M`.
-/

noncomputable section

open MeasureTheory Topology Filter CliffordAlgebra Module

set_option linter.unusedSectionVars false

namespace GSpinGGP

/-! ## 1. `𝔭⁰ ⊆ C(V)_{≥0}` and the contracting cocharacter -/

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

section Flag

variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V] {Q : QuadraticForm F V}

/-- An element of `𝔭⁰_F` preserves every step `V_{≥w}` of the weight filtration of the flag (for
`w ≤ 0`, `V_{≥w}` is an orthogonal and `ad X` is skew). -/
theorem presFil_adV_of_mem_lieFlagStab {Fl : IsotropicFlag Q} {X : CliffordAlgebra Q}
    (hX : X ∈ lieFlagStab Fl) : PresFil (flagWt Fl) (adV Q X) := by
  intro w v hv
  by_cases hw : 1 ≤ w
  · rw [Fl.flagWt_of_pos hw] at hv ⊢
    exact hX.2 _ v hv
  · rw [Fl.flagWt_of_nonpos (by omega)] at hv ⊢
    intro t ht
    have h1 := hv _ (hX.2 _ t ht)
    change bform Q t (adV Q X v) = 0
    change bform Q (adV Q X t) v = 0 at h1
    rw [← neg_eq_zero, ← bform_adV hX.1.1]
    exact h1

/-- **`𝔭_F ⊆ C(V)_{≥0}`**: an element of `flagStabLie Q Fl` (including scalars) has weight `≥ 0`
for the weight filtration of `C(V)` attached to the flag (`mem_wtFil_zero_of_mem_gspin`). -/
theorem mem_wtFil_zero_of_mem_flagStabLie (hQ : IsNondeg Q) {Fl : IsotropicFlag Q}
    {X : CliffordAlgebra Q} (hX : X ∈ flagStabLie Q Fl) : X ∈ wtFil Q (flagWt Fl) 0 :=
  mem_wtFil_zero_of_mem_gspin hQ Fl.isWtFil (Fl.orthogonal_flagWt_le hQ) hX.1 hX.2

/-- **`𝔭⁰_F ⊆ C(V)_{≥0}`**: an element of the parabolic subalgebra of an isotropic flag has
weight `≥ 0` for the weight filtration of `C(V)` attached to the flag
(`mem_wtFil_zero_of_mem_flagStabLie`). -/
theorem mem_wtFil_zero_of_mem_lieFlagStab (hQ : IsNondeg Q) {Fl : IsotropicFlag Q}
    {X : CliffordAlgebra Q} (hX : X ∈ lieFlagStab Fl) : X ∈ wtFil Q (flagWt Fl) 0 :=
  mem_wtFil_zero_of_mem_flagStabLie hQ ⟨hX.1.1, presFil_adV_of_mem_lieFlagStab hX⟩

/-- **The contracting cocharacter on the Lie algebra** (Thesis §5.1.2; Borel–Tits): there is
`T ∈ GSpin(V)` (a lift of a cocharacter of the centre of the Levi subgroup of `P_F`) such that
`T^k X T^{-k}` converges for every `X ∈ 𝔭⁰_F` and `T^k N T^{-k} → 0` for every `N ∈ 𝔫_F`. -/
theorem exists_contract_lieFlag (hQ : IsNondeg Q) (Fl : IsotropicFlag Q) :
    ∃ T : GSpin Q,
      (∀ X ∈ lieFlagStab Fl, ∃ L, Tendsto (fun k : ℕ => gConj (T ^ k) X) atTop (𝓝 L)) ∧
      ∀ N ∈ lieFlagUnip Fl, Tendsto (fun k : ℕ => gConj (T ^ k) N) atTop (𝓝 0) := by
  obtain ⟨ι, _, _, b, wt, hs⟩ := exists_flagSplitting hQ Fl
  obtain ⟨τ, hτ0, hτ1⟩ := NormedField.exists_norm_lt_one F
  have hτ : τ ≠ 0 := norm_pos_iff.1 hτ0
  obtain ⟨T, hT⟩ := hs.exists_cochar_lift hQ hτ
  exact ⟨T, fun X hX => exists_tendsto_gConj_pow_bMonSpan_zero hτ hτ1 hT
      (wtFil_le_bMonSpan hs 0 (mem_wtFil_zero_of_mem_lieFlagStab hQ hX)),
    fun N hN => tendsto_gConj_pow_bMonSpan hτ hτ1 hT
      (wtFil_le_bMonSpan hs 1 (mem_wtFil_one_of_mem_lieFlagUnip hQ hN))⟩

end Flag

namespace GGPData

/-! ## 2. The contracting element and all-or-nothing fibres -/

variable (d : GGPData F)

/-- **The contracting element of `G(F)`**: there is `T ∈ G(F)` such that `T^k X T^{-k}` converges
for every `X ∈ 𝔭⁰` and `T^k N T^{-k} → 0` for every `N ∈ 𝔲` (`exists_contract_lieFlag` on each
factor). -/
theorem exists_tendsto_conj_liePar (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    ∃ T : ↥d.G,
      (∀ X ∈ d.liePar FW FV, ∃ L : d.ambient, Tendsto (fun k : ℕ =>
        (((T ^ k : ↥d.G) : d.ambientˣ) : d.ambient) * X *
          ((((T ^ k : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)) atTop (𝓝 L)) ∧
      ∀ N ∈ d.lieUnip FW FV, Tendsto (fun k : ℕ =>
        (((T ^ k : ↥d.G) : d.ambientˣ) : d.ambient) * N *
          ((((T ^ k : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)) atTop (𝓝 0) := by
  obtain ⟨TW, hW1, hW2⟩ := exists_contract_lieFlag d.nondeg FW
  obtain ⟨TV, hV1, hV2⟩ := exists_contract_lieFlag d.nondeg_QV FV
  refine ⟨d.pair (TW, TV), ?_⟩
  have hc : ∀ (k : ℕ) (Y : d.ambient),
      (((d.pair (TW, TV) ^ k : ↥d.G) : d.ambientˣ) : d.ambient) * Y *
        ((((d.pair (TW, TV) ^ k : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) =
      (gConj (TW ^ k) Y.1, gConj (TV ^ k) Y.2) := by
    intro k Y
    rw [← map_pow]
    rfl
  refine ⟨fun X hX => ?_, fun N hN => ?_⟩
  · obtain ⟨-, h1, h2⟩ := hX
    obtain ⟨L1, hL1⟩ := hW1 _ h1
    obtain ⟨L2, hL2⟩ := hV1 _ h2
    refine ⟨(L1, L2), ?_⟩
    simp only [hc]
    exact hL1.prodMk_nhds hL2
  · obtain ⟨-, h1, h2⟩ := hN
    simp only [hc]
    rw [show (0 : d.ambient) = (0, 0) from rfl]
    exact (hW2 _ h1).prodMk_nhds (hV2 _ h2)

/-- `ω` is invariant under `Ad(g)` in both directions. -/
theorem IsLieDescentNbhd.adLie0_mem_iff {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G}
    (hω : d.IsLieDescentNbhd ω Ω₀) (g : ↥d.G) (X : ↥d.lieZero) :
    d.adLie0 g X ∈ ω ↔ X ∈ ω := by
  refine ⟨fun h => ?_, hω.adLie0_mem g X⟩
  have e : d.adLie0 g⁻¹ (d.adLie0 g X) = X := by
    apply Subtype.ext
    simp only [coe_adLie0, Subgroup.coe_inv, inv_inv]
    simp [mul_assoc]
  rw [← e]
  exact hω.adLie0_mem _ _ h

/-- **All-or-nothing fibres** (Waldspurger 2010 §8.2): for a descent neighbourhood `ω`, a parabolic
`P = MU`, `X ∈ 𝔭⁰` and `N ∈ 𝔲`, `X + N ∈ ω ↔ X ∈ ω`.  So the fibre `X + 𝔲(F)` meets `ω` only if it
lies in `ω`.  Conjugation by the powers of a contracting `T ∈ G(F)`
(`exists_tendsto_conj_liePar`) sends `X + N` and `X` to the same limit (the Levi component of `X`),
and `ω` is open, closed and invariant (`mem_iff_of_tendsto_of_isClopen`).  Only the topology and
the invariance of `ω` are used: no smallness, and `P` need not be proper. -/
theorem IsLieDescentNbhd.add_lieUnip_mem_iff {ω : Set ↥d.lieZero} {Ω₀ : Set ↥d.G}
    (hω : d.IsLieDescentNbhd ω Ω₀) (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    {X : ↥d.lieZero} (hX : (X : d.ambient) ∈ d.liePar FW FV) (N : ↥(d.lieUnip FW FV)) :
    (⟨(X : d.ambient) + N, d.lie0.add_mem X.property
      (d.lieUnip_le_lie0 FW FV N.property)⟩ : ↥d.lieZero) ∈ ω ↔ X ∈ ω := by
  obtain ⟨T, hT1, hT2⟩ := d.exists_tendsto_conj_liePar FW FV
  obtain ⟨L, hL⟩ := hT1 _ hX
  have hLmem : L ∈ d.lieZero :=
    d.isClosed_lieZero.mem_of_tendsto hL
      (Eventually.of_forall fun k => (d.adLie0 (T ^ k) X).property)
  have hX' : Tendsto (fun k : ℕ => d.adLie0 (T ^ k) X) atTop (𝓝 ⟨L, hLmem⟩) := by
    rw [tendsto_subtype_rng]
    exact hL
  have hXN : Tendsto (fun k : ℕ => d.adLie0 (T ^ k)
      ⟨(X : d.ambient) + N, d.lie0.add_mem X.property
        (d.lieUnip_le_lie0 FW FV N.property)⟩) atTop (𝓝 ⟨L, hLmem⟩) := by
    rw [tendsto_subtype_rng]
    have := isTopologicalRing_of_moduleTopology F d.ambient
    have h := hL.add (hT2 _ N.property)
    rw [add_zero] at h
    refine h.congr fun k => ?_
    simp only [coe_adLie0, mul_add, add_mul]
  exact mem_iff_of_tendsto_of_isClopen hω.isOpen hω.isClosed
    (fun k => IsLieDescentNbhd.adLie0_mem_iff d hω (T ^ k)) hXN hX'


/-! ## 3. Weights on the ambient algebra; `e^X ∈ P(F)` and `e^{−X} e^{X+N} ∈ U(F)` -/

theorem fst_mem_wtFil_zero_of_mem_parabolicLie {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {X : d.ambient} (hX : X ∈ d.parabolicLie FW FV) :
    X.1 ∈ wtFil d.QW (flagWt FW) 0 ∧ X.2 ∈ wtFil d.QV (flagWt FV) 0 :=
  ⟨mem_wtFil_zero_of_mem_flagStabLie d.nondeg hX.1,
    mem_wtFil_zero_of_mem_flagStabLie d.nondeg_QV hX.2⟩

theorem fst_mem_wtFil_zero_of_mem_liePar {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {X : d.ambient} (hX : X ∈ d.liePar FW FV) :
    X.1 ∈ wtFil d.QW (flagWt FW) 0 ∧ X.2 ∈ wtFil d.QV (flagWt FV) 0 :=
  ⟨mem_wtFil_zero_of_mem_lieFlagStab d.nondeg hX.2.1,
    mem_wtFil_zero_of_mem_lieFlagStab d.nondeg_QV hX.2.2⟩

theorem fst_mem_wtFil_one_of_mem_lieUnip {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {N : d.ambient} (hN : N ∈ d.lieUnip FW FV) :
    N.1 ∈ wtFil d.QW (flagWt FW) 1 ∧ N.2 ∈ wtFil d.QV (flagWt FV) 1 :=
  ⟨mem_wtFil_one_of_mem_lieFlagUnip d.nondeg hN.2.1,
    mem_wtFil_one_of_mem_lieFlagUnip d.nondeg_QV hN.2.2⟩

/-- The weight filtration `C(W)_{≥k} × C(V)_{≥k}` of the ambient algebra attached to a pair of
flags. -/
def wtFilAmb (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (k : ℤ) :
    Submodule F d.ambient :=
  (wtFil d.QW (flagWt FW) k).prod (wtFil d.QV (flagWt FV) k)

theorem wtFilAmb_anti (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    Antitone (d.wtFilAmb FW FV) := fun _ _ h _ hx => ⟨wtFil_anti h hx.1, wtFil_anti h hx.2⟩

theorem mul_mem_wtFilAmb (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) (a b : ℤ)
    (x y : d.ambient) (hx : x ∈ d.wtFilAmb FW FV a) (hy : y ∈ d.wtFilAmb FW FV b) :
    x * y ∈ d.wtFilAmb FW FV (a + b) :=
  ⟨mul_mem_wtFil hx.1 hy.1, mul_mem_wtFil hx.2 hy.2⟩

theorem one_mem_wtFilAmb (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    (1 : d.ambient) ∈ d.wtFilAmb FW FV 0 :=
  ⟨by simpa using algebraMap_mem_wtFil (Q := d.QW) (Vf := flagWt FW) (1 : F) le_rfl,
    by simpa using algebraMap_mem_wtFil (Q := d.QV) (Vf := flagWt FV) (1 : F) le_rfl⟩

/-- The weight `≥ 0` part `C(W)_{≥0} × C(V)_{≥0}` of the ambient algebra as a subalgebra (its
carrier is `wtFilAmb FW FV 0`). -/
private abbrev wtSub (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV) :
    Subalgebra F d.ambient :=
  (wtFilZeroSubalgebra d.QW (flagWt FW)).prod (wtFilZeroSubalgebra d.QV (flagWt FV))

/-- An element of `G(F)` with value in the weight `≥ 0` subalgebra has its inverse there too. -/
private theorem inv_mem_wtSub {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV} {g : ↥d.G}
    (hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) ∈ wtSub d FW FV) :
    ((((g : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) ∈ wtSub d FW FV :=
  val_inv_mem_subalgebra (wtSub d FW FV) (g : d.ambientˣ) hg

/-- **`e^X ∈ P(F)` for `X ∈ 𝔭`** (including scalars), wherever `e^X` is defined and lies in
`G(F)`: `𝔭` has weight `≥ 0` on both factors (`fst_mem_wtFil_zero_of_mem_parabolicLie`), the
weight `≥ 0` part is a closed subalgebra, so it contains `e^X` and (finite dimension) its inverse,
and such elements stabilize the flags (`mem_flagStab_of_mem_wtFil`).  No smallness of `X` is
used. -/
theorem mem_parabolicP_of_expA_parabolicLie {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {X : d.ambient} (hX : X ∈ d.parabolicLie FW FV) {g : ↥d.G}
    (hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X) :
    g ∈ d.parabolicP FW FV := by
  have hXS : X ∈ wtSub d FW FV := d.fst_mem_wtFil_zero_of_mem_parabolicLie hX
  have ha : (((g : ↥d.G) : d.ambientˣ) : d.ambient) ∈ wtSub d FW FV := by
    rw [hg]; exact expA_mem_subalgebra _ hXS
  have hb := d.inv_mem_wtSub ha
  exact ⟨mem_flagStab_of_mem_wtFil (g := d.fst g) ha.1 hb.1,
    mem_flagStab_of_mem_wtFil (g := d.snd g) ha.2 hb.2⟩

/-- **`e^X ∈ P(F)` for `X ∈ 𝔭⁰`** (Waldspurger 2010 §8.2), wherever `e^X` is defined and lies in
`G(F)` (`mem_parabolicP_of_expA_parabolicLie`).  No smallness of `X` is used. -/
theorem mem_parabolicP_of_expA {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {X : d.ambient} (hX : X ∈ d.liePar FW FV) {g : ↥d.G}
    (hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X) :
    g ∈ d.parabolicP FW FV :=
  d.mem_parabolicP_of_expA_parabolicLie
    ⟨⟨hX.2.1.1.1, presFil_adV_of_mem_lieFlagStab hX.2.1⟩,
     ⟨hX.2.2.1.1, presFil_adV_of_mem_lieFlagStab hX.2.2⟩⟩ hg

/-- **`e^{−X} e^{X+N} ∈ U(F)` for `X ∈ 𝔭⁰`, `N ∈ 𝔲`** (Waldspurger 2010 §8.2), stated without
`e^{−X}`: if `g, g' ∈ G(F)` are `e^X` and `e^{X+N}`, then `g⁻¹ g' ∈ U(F)`.  Both exponential series
converge (`e^X, e^{X+N}` are units), `(X + N)ⁿ − Xⁿ` has weight `≥ 1` on both factors
(`add_pow_sub_pow_mem_of_filtration`: `𝔭⁰` has weight `≥ 0` and `𝔲` weight `≥ 1`), so
`g' − g` has weight `≥ 1` (`expA_sub_expA_mem_of_ne_zero`) and so has `g⁻¹ g' − 1 = g⁻¹ (g' − g)`;
then `mem_flagUnip_of_sub_one_mem_wtFil` on each factor.  No smallness of `X` is used. -/
theorem inv_mul_mem_parabolicU_of_expA {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {X N : d.ambient} (hX : X ∈ d.liePar FW FV) (hN : N ∈ d.lieUnip FW FV) {g g' : ↥d.G}
    (hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X)
    (hg' : (((g' : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X + N)) :
    g⁻¹ * g' ∈ d.parabolicU FW FV := by
  have hXS : X ∈ wtSub d FW FV := d.fst_mem_wtFil_zero_of_mem_liePar hX
  have hNI : N ∈ d.wtFilAmb FW FV 1 := d.fst_mem_wtFil_one_of_mem_lieUnip hN
  have hNS : N ∈ wtSub d FW FV := d.wtFilAmb_anti FW FV (show (0 : ℤ) ≤ 1 by norm_num) hNI
  set a := (((g : ↥d.G) : d.ambientˣ) : d.ambient)
  set a' := (((g' : ↥d.G) : d.ambientˣ) : d.ambient)
  set b := ((((g : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient)
  have hba : b * a = 1 := Units.inv_mul _
  have hdiff : a' - a ∈ d.wtFilAmb FW FV 1 := by
    rw [hg, hg']
    exact expA_sub_expA_mem_of_ne_zero F _ (hg ▸ Units.ne_zero _) (hg' ▸ Units.ne_zero _)
      (add_pow_sub_pow_mem_of_filtration _ (d.wtFilAmb_anti FW FV) (d.mul_mem_wtFilAmb FW FV)
        (d.one_mem_wtFilAmb FW FV) (by norm_num) hXS hNI)
  have ha' : a' ∈ wtSub d FW FV := by
    rw [hg']; exact expA_mem_subalgebra _ (add_mem hXS hNS)
  have ha : a ∈ wtSub d FW FV := by rw [hg]; exact expA_mem_subalgebra _ hXS
  have hb : b ∈ wtSub d FW FV := d.inv_mem_wtSub ha
  have hb' := d.inv_mem_wtSub ha'
  -- `u = g⁻¹ g'`: `u − 1 = b (a' − a)` and `u⁻¹ = g'⁻¹ g`
  have hu1 : ((((g⁻¹ * g' : ↥d.G) : d.ambientˣ) : d.ambient)) - 1 ∈ d.wtFilAmb FW FV 1 := by
    have e : ((((g⁻¹ * g' : ↥d.G) : d.ambientˣ) : d.ambient)) - 1 = b * (a' - a) := by
      rw [mul_sub, hba]; simp [a', b]
    rw [e]
    simpa using d.mul_mem_wtFilAmb FW FV 0 1 _ _ hb hdiff
  have hu2 : (((((g⁻¹ * g' : ↥d.G) : d.ambientˣ))⁻¹ : d.ambientˣ) : d.ambient) ∈
      wtSub d FW FV := by
    have e : (((((g⁻¹ * g' : ↥d.G) : d.ambientˣ))⁻¹ : d.ambientˣ) : d.ambient) =
        ((((g' : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) * a := by
      simp [a]
    rw [e]; exact Subalgebra.mul_mem _ hb' ha
  exact ⟨mem_flagUnip_of_sub_one_mem_wtFil (u := d.fst (g⁻¹ * g')) hu1.1 hu2.1,
    mem_flagUnip_of_sub_one_mem_wtFil (u := d.snd (g⁻¹ * g')) hu1.2 hu2.2⟩

/-! ## 4. The increment of `N ↦ e^{−X} e^{X+N}` (towards the change of variables) -/

/-- **`u(M) − 1` has the weight of `M`**: for `X ∈ 𝔭⁰`, `M` of weight `≥ k` (`k ≥ 0`) and
`g, g_M ∈ G(F)` equal to `e^X, e^{X+M}`, `g⁻¹ g_M − 1` has weight `≥ k`
(`(X + M)ⁿ − Xⁿ` has weight `≥ k`, `add_pow_sub_pow_mem_of_filtration`, and both exponential
series converge). -/
theorem inv_mul_expA_sub_one_mem {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {X M : d.ambient} (hX : X ∈ d.liePar FW FV) {k : ℤ} (hk : 0 ≤ k)
    (hMk : M ∈ d.wtFilAmb FW FV k) {g gM : ↥d.G}
    (hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X)
    (hgM : (((gM : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X + M)) :
    (((g⁻¹ * gM : ↥d.G) : d.ambientˣ) : d.ambient) - 1 ∈ d.wtFilAmb FW FV k := by
  have hXS : X ∈ wtSub d FW FV := d.fst_mem_wtFil_zero_of_mem_liePar hX
  have hdiff : (((gM : ↥d.G) : d.ambientˣ) : d.ambient) -
      (((g : ↥d.G) : d.ambientˣ) : d.ambient) ∈ d.wtFilAmb FW FV k := by
    rw [hg, hgM]
    exact expA_sub_expA_mem_of_ne_zero F _ (hg ▸ Units.ne_zero _) (hgM ▸ Units.ne_zero _)
      (add_pow_sub_pow_mem_of_filtration _ (d.wtFilAmb_anti FW FV) (d.mul_mem_wtFilAmb FW FV)
        (d.one_mem_wtFilAmb FW FV) hk hXS hMk)
  have ha : (((g : ↥d.G) : d.ambientˣ) : d.ambient) ∈ wtSub d FW FV := by
    rw [hg]; exact expA_mem_subalgebra _ hXS
  have hb := d.inv_mem_wtSub ha
  have hba : ((((g : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) *
      (((g : ↥d.G) : d.ambientˣ) : d.ambient) = 1 := Units.inv_mul _
  have e : (((g⁻¹ * gM : ↥d.G) : d.ambientˣ) : d.ambient) - 1 =
      ((((g : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) *
        ((((gM : ↥d.G) : d.ambientˣ) : d.ambient) - (((g : ↥d.G) : d.ambientˣ) : d.ambient)) := by
    rw [mul_sub, hba]; simp
  rw [e]
  simpa using d.mul_mem_wtFilAmb FW FV 0 k _ _ hb hdiff

/-- **The increment of `u(N) = e^{−X} e^{X+N}` raises the weight** (the filtration property behind
Waldspurger 2010 §8.2, "préserve les mesures"): for `X ∈ 𝔭⁰`, `N ∈ 𝔲`, `M` of weight `≥ k`,
and `g, g_N, g_M, g_{N+M} ∈ G(F)` equal to `e^X, e^{X+N}, e^{X+M}, e^{X+N+M}`,
`u(N + M) − u(N) − (u(M) − 1)` has weight `≥ k + 1`, where `u(·) = g⁻¹ g_·`
(`expA_second_diff_mem_of_filtration` with `Y = X`, `δ = N` of weight `≥ 1`).  Taking `N ∈ 𝔲` of
weight `≥ k` too, `M ↦ u(M) − 1` is additive modulo weight `≥ k + 1`
(`inv_mul_expA_smul_mem` gives homogeneity).  Its linear part `(1 − e^{−ad X})/ad X` is not the
identity, and the logarithm on `U(F)` is not used. -/
theorem inv_mul_expA_increment_mem {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {X N M : d.ambient} (hX : X ∈ d.liePar FW FV) (hN : N ∈ d.lieUnip FW FV) {k : ℤ}
    (hk : 0 ≤ k) (hMk : M ∈ d.wtFilAmb FW FV k) {g gN gM gNM : ↥d.G}
    (hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X)
    (hgN : (((gN : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X + N))
    (hgM : (((gM : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X + M))
    (hgNM : (((gNM : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X + N + M)) :
    (((g⁻¹ * gNM : ↥d.G) : d.ambientˣ) : d.ambient) -
        (((g⁻¹ * gN : ↥d.G) : d.ambientˣ) : d.ambient) -
        ((((g⁻¹ * gM : ↥d.G) : d.ambientˣ) : d.ambient) - 1) ∈ d.wtFilAmb FW FV (k + 1) := by
  have hXS : X ∈ wtSub d FW FV := d.fst_mem_wtFil_zero_of_mem_liePar hX
  have h4 := expA_second_diff_mem_of_filtration F (d.wtFilAmb FW FV) (d.wtFilAmb_anti FW FV)
    (d.mul_mem_wtFilAmb FW FV) (d.one_mem_wtFilAmb FW FV) (show (0 : ℤ) ≤ 1 by norm_num) hk
    hXS (d.fst_mem_wtFil_one_of_mem_lieUnip hN) hMk (hgNM ▸ Units.ne_zero _)
    (hgN ▸ Units.ne_zero _) (hgM ▸ Units.ne_zero _) (hg ▸ Units.ne_zero _)
  have ha : (((g : ↥d.G) : d.ambientˣ) : d.ambient) ∈ wtSub d FW FV := by
    rw [hg]; exact expA_mem_subalgebra _ hXS
  have hb := d.inv_mem_wtSub ha
  have hba : ((((g : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) *
      (((g : ↥d.G) : d.ambientˣ) : d.ambient) = 1 := Units.inv_mul _
  have e : (((g⁻¹ * gNM : ↥d.G) : d.ambientˣ) : d.ambient) -
        (((g⁻¹ * gN : ↥d.G) : d.ambientˣ) : d.ambient) -
        ((((g⁻¹ * gM : ↥d.G) : d.ambientˣ) : d.ambient) - 1) =
      ((((g : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) *
        (expA F (X + N + M) - expA F (X + N) - expA F (X + M) + expA F X) := by
    rw [← hg, ← hgN, ← hgM, ← hgNM, mul_add, mul_sub, mul_sub, hba]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
    abel
  rw [e]
  simpa [add_comm] using d.mul_mem_wtFilAmb FW FV 0 (1 + k) _ _ hb h4

/-- **Homogeneity of `M ↦ u(M) − 1` modulo higher weight**: for `X ∈ 𝔭⁰`, `M` of weight `≥ k`,
`c ∈ F` and `g, g_M, g_{cM} ∈ G(F)` equal to `e^X, e^{X+M}, e^{X+cM}`,
`u(cM) − 1 − c (u(M) − 1)` has weight `≥ 2k`, where `u(·) = g⁻¹ g_·`
(`expA_smul_sub_mem_of_filtration`). -/
theorem inv_mul_expA_smul_mem {FW : IsotropicFlag d.QW} {FV : IsotropicFlag d.QV}
    {X M : d.ambient} (hX : X ∈ d.liePar FW FV) {k : ℤ} (hk : 0 ≤ k)
    (hMk : M ∈ d.wtFilAmb FW FV k) (c : F) {g gM gcM : ↥d.G}
    (hg : (((g : ↥d.G) : d.ambientˣ) : d.ambient) = expA F X)
    (hgM : (((gM : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X + M))
    (hgcM : (((gcM : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X + c • M)) :
    (((g⁻¹ * gcM : ↥d.G) : d.ambientˣ) : d.ambient) - 1 -
        c • ((((g⁻¹ * gM : ↥d.G) : d.ambientˣ) : d.ambient) - 1) ∈ d.wtFilAmb FW FV (k + k) := by
  have hXS : X ∈ wtSub d FW FV := d.fst_mem_wtFil_zero_of_mem_liePar hX
  have h3 := expA_smul_sub_mem_of_filtration F (d.wtFilAmb FW FV) (d.wtFilAmb_anti FW FV)
    (d.mul_mem_wtFilAmb FW FV) (d.one_mem_wtFilAmb FW FV) hk hXS hMk c
    (hgcM ▸ Units.ne_zero _) (hgM ▸ Units.ne_zero _) (hg ▸ Units.ne_zero _)
  have ha : (((g : ↥d.G) : d.ambientˣ) : d.ambient) ∈ wtSub d FW FV := by
    rw [hg]; exact expA_mem_subalgebra _ hXS
  have hb := d.inv_mem_wtSub ha
  have hba : ((((g : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) *
      (((g : ↥d.G) : d.ambientˣ) : d.ambient) = 1 := Units.inv_mul _
  have e : (((g⁻¹ * gcM : ↥d.G) : d.ambientˣ) : d.ambient) - 1 -
        c • ((((g⁻¹ * gM : ↥d.G) : d.ambientˣ) : d.ambient) - 1) =
      ((((g : ↥d.G) : d.ambientˣ)⁻¹ : d.ambientˣ) : d.ambient) *
        (expA F (X + c • M) - expA F X - c • (expA F (X + M) - expA F X)) := by
    rw [← hg, ← hgM, ← hgcM, mul_sub, mul_sub, mul_smul_comm, mul_sub, hba]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
  rw [e]
  simpa using d.mul_mem_wtFilAmb FW FV 0 (k + k) _ _ hb h3

end GGPData

end GSpinGGP
