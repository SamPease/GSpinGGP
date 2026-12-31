/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.SquareIntegrable
import GSpinGGP.Foundations.RegularRestriction
import GSpinGGP.Foundations.WeilUnfolding
import GSpinGGP.Foundations.ModularCharacterNormal
import GSpinGGP.Foundations.HaarNormalQuotient
import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.Irreducible
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Square-integrable representations modulo a split centre are weakly contained in `leftRegular`

Let `M` be a unimodular, locally compact, Hausdorff, second-countable topological group, `A ≤ M` a
closed normal subgroup, and `H : M → E` a continuous homomorphism into a finite-dimensional real
normed space `E` such that `ker(H|_A)` is compact open in `A` and `H(A)` is a full-rank
`ℤ`-lattice in `E`.  Then every unitary representation `ω` of `M` that is square-integrable modulo
`A` (`IsSquareIntegrableMod A ω`) is weakly contained in the left regular representation
`leftRegular M` (`IsSquareIntegrableMod.weaklyContainedIn_leftRegular`).

Proof:
1. Unimodularity of `A` and `M ⧸ A` follows from unimodularity of `M` and invariance of the
   compact open subgroup `ker(H|_A)` under conjugation (`ModularCharacterNormal`,
   `ModularCharacter`).
2. Schur orthogonality modulo `A` (Tau Ceti's
   `ContRepresentation.IsTopologicallyIrreducible.exists_lintegral_normCoeffMod_sq_eq`) and the
   polarization identity give
   `∫_{M/A} conj(⟪ω(g⁻¹ x) v, v⟫) ⟪ω(x) v, v⟫ d(xA) = (‖v‖² / d₀) ⟪ω(g) v, v⟫`.
3. Weil's formula (`exists_integral_eq_integral_quotient_smul_haar`,
   `IsWeilMeasure.integrable_fibre_and_integral_eq`) lets us cut off `x ↦ ⟪ω(x) v, v⟫` along the
   `ℓ^∞`-boxes `B_N` of a `ℤ`-basis of the lattice `H(A) ⊆ E`: the resulting functions
   `Ψ_N ∈ L²(M)` have diagonal coefficients converging uniformly on every compact subset of `M`
   to `g ↦ ⟪ω(g) v, v⟫`.

Unified: no local field is involved; the result is a theorem of locally compact groups.
-/

open MeasureTheory Topology Filter Module
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace GSpinGGP

/-! ## 1. Unimodularity and Weil measure for a closed normal subgroup -/

section UnimodularQuotient

variable {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [LocallyCompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- An automorphism of a locally compact group preserving a nonempty compact open set has
`mulEquivHaarChar = 1`. -/
private theorem mulEquivHaarChar_eq_one_of_mapsTo_compactOpen {A : Type*} [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] (α : A ≃ₜ* A) {K : Set A} (hKo : IsOpen K)
    (hKc : IsCompact K) (hKne : K.Nonempty) (hK : α ⁻¹' K = K) :
    mulEquivHaarChar α = 1 := by
  let μ : Measure A := Measure.haar
  have h1 := mulEquivHaarChar_smul_integral_map (μ := μ) (f := K.indicator (1 : A → ℝ)) α
  have hint_eq : ∫ x, K.indicator (1 : A → ℝ) x ∂(μ.map α) =
      ∫ x, K.indicator (1 : A → ℝ) x ∂μ := by
    change ∫ x, K.indicator (1 : A → ℝ) x ∂(μ.map α.toHomeomorph) = _
    rw [α.toHomeomorph.measurableEmbedding.integral_map]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hx : α x ∈ K ↔ x ∈ K := by
      change x ∈ α ⁻¹' K ↔ x ∈ K; rw [hK]
    by_cases h : x ∈ K
    · simp [hx.2 h, h]
    · simp [mt hx.1 h, h]
  rw [hint_eq, integral_indicator_one hKo.measurableSet, NNReal.smul_def, smul_eq_mul] at h1
  have hpos : 0 < μ.real K := ENNReal.toReal_pos (hKo.measure_pos μ hKne).ne' hKc.measure_lt_top.ne
  exact NNReal.coe_injective (mul_right_cancel₀ hpos.ne' (h1.trans (one_mul _).symm))

/-- Conjugation by `m : M` on a normal subgroup `A`, as a continuous automorphism of `A`. -/
private def conjNormalHomeo (A : Subgroup M) [A.Normal] (m : M) : ↥A ≃ₜ* ↥A where
  toMulEquiv := MulAut.conjNormal m
  continuous_toFun := continuous_induced_rng.2 <|
    (IsTopologicalGroup.continuous_conj m).comp continuous_subtypeVal
  continuous_invFun := continuous_induced_rng.2 <|
    (IsTopologicalGroup.continuous_conj m⁻¹).comp continuous_subtypeVal

/-- If `M` is unimodular and `A ≤ M` is a closed normal subgroup with a compact open subgroup `A₀`
invariant under `M`-conjugation, then `mulEquivHaarChar (conjNormalHomeo A m) = 1`, both `A`
and `M ⧸ A` are unimodular, and `(cW • Measure.haar).map (normalQuotHomeomorph A)` is a Weil
measure on `CosetSpace A.subtype` for some `cW ∈ (0, ∞)`. -/
private theorem exists_weil_and_unimodular
    [(Measure.haar : Measure M).IsMulRightInvariant]
    (A : Subgroup M) [A.Normal] (hA : IsClosed (A : Set M)) [LocallyCompactSpace ↥A]
    [MeasurableSpace (M ⧸ A)] [BorelSpace (M ⧸ A)]
    {A₀ : Subgroup ↥A} (hA₀o : IsOpen (A₀ : Set ↥A)) (hA₀c : IsCompact (A₀ : Set ↥A))
    (hA₀conj : ∀ (m : M) (a : ↥A), a ∈ A₀ → (MulAut.conjNormal m a : ↥A) ∈ A₀) :
    (Measure.haar : Measure ↥A).IsMulRightInvariant ∧
    (Measure.haar : Measure (M ⧸ A)).IsMulRightInvariant ∧
    ∃ cW : ℝ≥0∞, cW ≠ 0 ∧ cW ≠ ⊤ ∧
      IsWeilMeasure A.subtype (Measure.haar : Measure M) (Measure.haar : Measure ↥A)
        ((cW • (Measure.haar : Measure (M ⧸ A))).map (normalQuotHomeomorph A)) := by
  have : IsClosed (A : Set M) := hA
  have hSES := TopologicalGroup.IsSES.ofClosedSubgroup A hA
  have hMmod : ∀ m : M, Measure.modularCharacter m = 1 := fun m =>
    DFunLike.congr_fun
      (Measure.modularCharacter_eq_one_of_isMulRightInvariant (Measure.haar : Measure M)) m
  have hchar : ∀ m : M, mulEquivHaarChar (conjNormalHomeo A m) = 1 := fun m => by
    have hα_pre : conjNormalHomeo A m ⁻¹' (A₀ : Set ↥A) = (A₀ : Set ↥A) := by
      ext a
      refine ⟨fun ha => ?_, fun ha => hA₀conj m a ha⟩
      have h1 := hA₀conj m⁻¹ (conjNormalHomeo A m a) ha
      have h2 : MulAut.conjNormal m⁻¹ (MulAut.conjNormal m a) = a := by
        ext; change m⁻¹ * (m * (a : M) * m⁻¹) * m⁻¹⁻¹ = (a : M); group
      rwa [show conjNormalHomeo A m a = MulAut.conjNormal m a from rfl, h2] at h1
    exact mulEquivHaarChar_eq_one_of_mapsTo_compactOpen (conjNormalHomeo A m) hA₀o hA₀c
      ⟨1, A₀.one_mem⟩ hα_pre
  have hAmod : ∀ a : ↥A, Measure.modularCharacter a = 1 := fun a => by
    rw [← hSES.modularCharacter_map a, hMmod]
  have hQmod : ∀ q : M ⧸ A, Measure.modularCharacter q = 1 := fun q => by
    induction q using QuotientGroup.induction_on with | H m =>
    have hrel :=
      hSES.modularCharacter_eq_mul_mulEquivHaarChar m (conjNormalHomeo A m) (fun _ => rfl)
    rw [hMmod m, hchar m, mul_one] at hrel
    exact hrel.symm
  have hA_right : (Measure.haar : Measure ↥A).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_modularCharacter_eq_one_of_regular Measure.haar hAmod
  have hQ_right : (Measure.haar : Measure (M ⧸ A)).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_modularCharacter_eq_one_of_regular Measure.haar hQmod
  obtain ⟨cW, hcW0, hcWtop, hquot⟩ :=
    exists_integral_eq_integral_quotient_smul_haar A hA (Measure.haar : Measure ↥A)
  refine ⟨hA_right, hQ_right, cW, hcW0, hcWtop, fun φ hφ hφc => ?_⟩
  let eA := normalQuotHomeomorph A
  rw [hquot φ hφ hφc, eA.measurableEmbedding.integral_map]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  have heq : eA q = CosetSpace.mk A.subtype (Quotient.out q) := by
    conv_lhs => rw [← Quotient.out_eq q]
    exact normalQuotHomeomorph_mk A (Quotient.out q)
  rw [heq, integral_fibre_out_mk]
  let x := Quotient.out q
  let α := conjNormalHomeo A x
  have hmap := mulEquivHaarChar_smul_integral_map (μ := (Measure.haar : Measure ↥A))
    (f := fun a : ↥A => φ ((a : M) * x)) α
  rw [hchar x, one_smul] at hmap
  change _ = ∫ a : ↥A, φ ((a : M) * x) ∂Measure.haar
  rw [← hmap]
  change _ = ∫ a : ↥A, φ ((a : M) * x) ∂((Measure.haar : Measure ↥A).map α.toHomeomorph)
  rw [α.toHomeomorph.measurableEmbedding.integral_map]
  refine integral_congr_ae (.of_forall fun a => ?_)
  change φ (x * (a : M)) = φ ((x * (a : M) * x⁻¹) * x)
  rw [inv_mul_cancel_right]

end UnimodularQuotient

/-! ## 2. Polarization of Schur orthogonality modulo `A` -/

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

omit [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M] in
/-- Helper for `exists_schur_mod_center` that eliminates `mQ = Quotient.instMeasurableSpace`
cleanly by `subst`. -/
private theorem exists_schur_mod_center_aux {A : Subgroup M} [A.Normal]
    (mM : MeasurableSpace M) (hmul : @MeasurableMul M mM _) (hinv : @MeasurableInv M _ mM)
    [mQ : MeasurableSpace (M ⧸ A)]
    (hmQ_eq : mQ = @Quotient.instMeasurableSpace M (QuotientGroup.leftRel A) mM)
    [hopen : OpensMeasurableSpace (M ⧸ A)]
    (μ : Measure (M ⧸ A))
    [hleft : μ.IsMulLeftInvariant] [hinvμ : μ.IsInvInvariant] [hpos : μ.IsOpenPosMeasure]
    {ω : UnitaryRep M} (hirr : ω.IsIrreducible)
    (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A)
    {v : ω.H} (hv : v ≠ 0)
    (hLv : MemLp (hχ.normCoeffMod v v) 2 μ) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ u w : ω.H,
      ∫⁻ q : M ⧸ A, ‖hχ.normCoeffMod u w q‖ₑ ^ 2 ∂μ =
        ENNReal.ofReal (‖u‖ ^ 2 * ‖w‖ ^ 2 / d₀) := by
  subst hmQ_eq
  have hirr' : ω.toContRepresentation.IsTopologicallyIrreducible :=
    (ContRepresentation.isTopologicallyIrreducible_iff_forall_closed_invariant _).2 hirr
  exact @ContRepresentation.IsTopologicallyIrreducible.exists_lintegral_normCoeffMod_sq_eq
    M ω.H _ _ _ _ ω.toContRepresentation A _ mM _ hopen μ hleft hmul hinv hinvμ hpos
    hirr' ω.isUnitary ω.strongCont hχ v v hv hv hLv

omit [T2Space M] in
/-- Pulling back `borel (M ⧸ A)` to `M` makes the quotient `σ`-algebra equal to `borel (M ⧸ A)`
while preserving `MeasurableMul M` and `MeasurableInv M`, allowing direct use of Tau Ceti's
Schur orthogonality modulo `A`. -/
private theorem exists_schur_mod_center {A : Subgroup M} [A.Normal] (hA : IsClosed (A : Set M))
    [mQ : MeasurableSpace (M ⧸ A)] [BorelSpace (M ⧸ A)]
    [(Measure.haar : Measure (M ⧸ A)).IsMulRightInvariant]
    {ω : UnitaryRep M} (hirr : ω.IsIrreducible)
    (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A)
    (hL : ∀ u w : ω.H, MemLp (hχ.normCoeffMod u w) 2 (Measure.haar : Measure (M ⧸ A)))
    {v : ω.H} (hv : v ≠ 0) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ u w : ω.H,
      ∫⁻ q : M ⧸ A, ‖hχ.normCoeffMod u w q‖ₑ ^ 2 ∂Measure.haar =
        ENNReal.ofReal (‖u‖ ^ 2 * ‖w‖ ^ 2 / d₀) := by
  have : IsClosed (A : Set M) := hA
  have : SecondCountableTopology (M ⧸ A) :=
    TopologicalSpace.Quotient.secondCountableTopology QuotientGroup.isOpenMap_coe
  have : (Measure.haar : Measure (M ⧸ A)).IsInvInvariant :=
    Measure.isInvInvariant_of_isMulRightInvariant _
  let mM : MeasurableSpace M :=
    MeasurableSpace.comap (QuotientGroup.mk : M → M ⧸ A) mQ
  have hmQ_eq : mQ = @Quotient.instMeasurableSpace M (QuotientGroup.leftRel A) mM := by
    ext s
    change MeasurableSet[mQ] s ↔ MeasurableSet[mM] (QuotientGroup.mk ⁻¹' s)
    exact ⟨fun hs => ⟨s, hs, rfl⟩,
      fun ⟨t, ht, hts⟩ => QuotientGroup.mk_surjective.preimage_injective hts ▸ ht⟩
  have hmul : @MeasurableMul M mM _ := by
    refine @MeasurableMul.mk M mM _ (fun c => ?_) (fun c => ?_)
    · rw [@measurable_iff_comap_le M M mM mM, MeasurableSpace.comap_comp]
      have h1 : (QuotientGroup.mk : M → M ⧸ A) ∘ (c * ·) =
          (QuotientGroup.mk c * ·) ∘ QuotientGroup.mk := funext fun _ => rfl
      rw [h1, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_const_mul (QuotientGroup.mk c)).comap_le
    · rw [@measurable_iff_comap_le M M mM mM, MeasurableSpace.comap_comp]
      have h1 : (QuotientGroup.mk : M → M ⧸ A) ∘ (· * c) =
          (· * QuotientGroup.mk c) ∘ QuotientGroup.mk := funext fun _ => rfl
      rw [h1, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_mul_const (QuotientGroup.mk c)).comap_le
  have hinv : @MeasurableInv M _ mM := by
    refine @MeasurableInv.mk M _ mM ?_
    rw [@measurable_iff_comap_le M M mM mM, MeasurableSpace.comap_comp]
    have h1 : (QuotientGroup.mk : M → M ⧸ A) ∘ Inv.inv =
        Inv.inv ∘ (QuotientGroup.mk : M → M ⧸ A) := funext fun _ => rfl
    rw [h1, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_inv.comap_le
  exact exists_schur_mod_center_aux mM hmul hinv hmQ_eq Measure.haar hirr hχ hv (hL v v)

omit [T2Space M] in
/-- **Polarized Schur orthogonality modulo `A`**: for `ω` square-integrable modulo `A` (with
`M ⧸ A` unimodular) and `v ≠ 0`, there is `d₀ > 0` such that
`∫_{M/A} conj(⟪ω(x) v, u₁⟫) ⟪ω(x) v, u₂⟫ d(xA) = (‖v‖² / d₀) ⟪u₁, u₂⟫` for all `u₁, u₂`. -/
private theorem exists_integral_prodCoeffMod_eq {A : Subgroup M} [A.Normal]
    (hA : IsClosed (A : Set M)) [MeasurableSpace (M ⧸ A)] [BorelSpace (M ⧸ A)]
    [(Measure.haar : Measure (M ⧸ A)).IsMulRightInvariant]
    {ω : UnitaryRep M} (hω : IsSquareIntegrableMod A ω) {v : ω.H} (hv : v ≠ 0) :
    ∃ (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A) (d₀ : ℝ), 0 < d₀ ∧
      (∀ u w : ω.H, MemLp (hχ.normCoeffMod u w) 2 (Measure.haar : Measure (M ⧸ A))) ∧
      ∀ u₁ u₂ : ω.H,
        ∫ q : M ⧸ A, prodCoeffMod (A := A) v u₁ u₂ q ∂Measure.haar =
          ((‖v‖ ^ 2 / d₀ : ℝ) : ℂ) * ⟪u₁, u₂⟫_ℂ := by
  obtain ⟨hirr, hχ, hL⟩ := (isSquareIntegrableMod_iff_memLp (A := A) (ω := ω)).1 hω
  obtain ⟨d₀, hd₀, hschur⟩ := exists_schur_mod_center hA hirr hχ hL hv
  refine ⟨hχ, d₀, hd₀, hL, fun u₁ u₂ => ?_⟩
  let μ : Measure (M ⧸ A) := Measure.haar
  have hdiag : ∀ u : ω.H,
      ∫ q : M ⧸ A, prodCoeffMod (A := A) v u u q ∂μ =
        ((‖v‖ ^ 2 * ‖u‖ ^ 2 / d₀ : ℝ) : ℂ) := fun u => by
    have hpt : (fun q => prodCoeffMod (A := A) v u u q) =
        fun q => ((hχ.normCoeffMod v u q ^ 2 : ℝ) : ℂ) := funext fun q => by
      induction q using QuotientGroup.induction_on with | H x =>
      rw [prodCoeffMod_mk hχ, hχ.normCoeffMod_mk, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      rfl
    rw [hpt, integral_complex_ofReal]
    congr 1
    have hnn : ∀ q, 0 ≤ hχ.normCoeffMod v u q ^ 2 := fun q => sq_nonneg _
    have hint : Integrable (fun q => hχ.normCoeffMod v u q ^ 2) μ := by
      have hm := (hL v u).integrable_mul (hL v u)
      exact hm.congr (.of_forall fun q => (sq _).symm)
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hnn) hint.aestronglyMeasurable]
    have hlin : (∫⁻ q, ENNReal.ofReal (hχ.normCoeffMod v u q ^ 2) ∂μ) =
        ∫⁻ q, ‖hχ.normCoeffMod v u q‖ₑ ^ 2 ∂μ :=
      lintegral_congr fun q => by
        rw [Real.eNorm_eq_ofReal (hχ.normCoeffMod_nonneg v u q),
          ENNReal.ofReal_pow (hχ.normCoeffMod_nonneg v u q)]
    rw [hlin, hschur v u, ENNReal.toReal_ofReal (by positivity)]
  -- Polarize `B(u₁, u₂) = ∫ prodCoeffMod v u₁ u₂` using the 4-term complex polarization identity.
  let B : ω.H → ω.H → ℂ := fun a b => ∫ q : M ⧸ A, prodCoeffMod (A := A) v a b q ∂μ
  have hB_pol : ∀ a b : ω.H,
      4 * B a b = B (a + b) (a + b) - B (a - b) (a - b) -
        Complex.I * B (a + Complex.I • b) (a + Complex.I • b) +
        Complex.I * B (a - Complex.I • b) (a - Complex.I • b) := fun a b => by
    have hI := integrable_prodCoeffMod (μ := μ) hχ hL v
    change 4 * ∫ q, prodCoeffMod (A := A) v a b q ∂μ =
      (∫ q, prodCoeffMod (A := A) v (a + b) (a + b) q ∂μ) -
        (∫ q, prodCoeffMod (A := A) v (a - b) (a - b) q ∂μ) -
        Complex.I * (∫ q, prodCoeffMod (A := A) v (a + Complex.I • b) (a + Complex.I • b) q ∂μ) +
        Complex.I * (∫ q, prodCoeffMod (A := A) v (a - Complex.I • b) (a - Complex.I • b) q ∂μ)
    have h1 := integral_sub (hI (a + b) (a + b)) (hI (a - b) (a - b))
    have h2 := integral_sub
      (f := fun q => prodCoeffMod (A := A) v (a + b) (a + b) q -
          prodCoeffMod (A := A) v (a - b) (a - b) q)
      (g := fun q => Complex.I * prodCoeffMod (A := A) v (a + Complex.I • b) (a + Complex.I • b) q)
      ((hI (a + b) (a + b)).sub (hI (a - b) (a - b)))
      ((hI (a + Complex.I • b) (a + Complex.I • b)).const_mul Complex.I)
    have h3 := integral_add
      (f := fun q => (prodCoeffMod (A := A) v (a + b) (a + b) q -
          prodCoeffMod (A := A) v (a - b) (a - b) q) -
          Complex.I * prodCoeffMod (A := A) v (a + Complex.I • b) (a + Complex.I • b) q)
      (g := fun q => Complex.I * prodCoeffMod (A := A) v (a - Complex.I • b) (a - Complex.I • b) q)
      (((hI (a + b) (a + b)).sub (hI (a - b) (a - b))).sub
        ((hI (a + Complex.I • b) (a + Complex.I • b)).const_mul Complex.I))
      ((hI (a - Complex.I • b) (a - Complex.I • b)).const_mul Complex.I)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← h1, ← h2, ← h3]
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only [prodCoeffMod, inner_add_right, inner_sub_right, inner_smul_right,
      map_add, map_sub, map_mul, Complex.conj_I]
    linear_combination (2 * conj ⟪ω.ρ (Quotient.out q) v, a⟫_ℂ *
      ⟪ω.ρ (Quotient.out q) v, b⟫_ℂ -
      2 * conj ⟪ω.ρ (Quotient.out q) v, b⟫_ℂ *
      ⟪ω.ρ (Quotient.out q) v, a⟫_ℂ) * Complex.I_sq
  have hinner : (4 : ℂ) * ⟪u₁, u₂⟫_ℂ =
      ((‖u₁ + u₂‖ ^ 2 : ℝ) : ℂ) - ((‖u₁ - u₂‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖u₁ + Complex.I • u₂‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖u₁ - Complex.I • u₂‖ ^ 2 : ℝ) : ℂ) := by
    have hsq : ∀ w : ω.H, ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := fun w => by
      push_cast; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w).symm
    simp only [hsq, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I]
    linear_combination (2 * ⟪u₁, u₂⟫_ℂ - 2 * ⟪u₂, u₁⟫_ℂ) * Complex.I_sq
  have h4ne : (4 : ℂ) ≠ 0 := by norm_num
  refine mul_left_cancel₀ h4ne ?_
  have h4 := hB_pol u₁ u₂
  change 4 * ∫ q, prodCoeffMod (A := A) v u₁ u₂ q ∂μ = _ at h4
  rw [h4]
  simp only [B, hdiag]
  calc ((‖v‖ ^ 2 * ‖u₁ + u₂‖ ^ 2 / d₀ : ℝ) : ℂ) -
        ((‖v‖ ^ 2 * ‖u₁ - u₂‖ ^ 2 / d₀ : ℝ) : ℂ) -
        Complex.I * ((‖v‖ ^ 2 * ‖u₁ + Complex.I • u₂‖ ^ 2 / d₀ : ℝ) : ℂ) +
        Complex.I * ((‖v‖ ^ 2 * ‖u₁ - Complex.I • u₂‖ ^ 2 / d₀ : ℝ) : ℂ)
      = ((‖v‖ ^ 2 / d₀ : ℝ) : ℂ) *
          (((‖u₁ + u₂‖ ^ 2 : ℝ) : ℂ) - ((‖u₁ - u₂‖ ^ 2 : ℝ) : ℂ) -
            Complex.I * ((‖u₁ + Complex.I • u₂‖ ^ 2 : ℝ) : ℂ) +
            Complex.I * ((‖u₁ - Complex.I • u₂‖ ^ 2 : ℝ) : ℂ)) := by
        push_cast; ring
    _ = ((‖v‖ ^ 2 / d₀ : ℝ) : ℂ) * (4 * ⟪u₁, u₂⟫_ℂ) := by rw [← hinner]
    _ = 4 * (((‖v‖ ^ 2 / d₀ : ℝ) : ℂ) * ⟪u₁, u₂⟫_ℂ) := by ring

end SchurPolarization

/-! ## 3. Lattice box counting and Følner approximation along `H : M → E` -/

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

/-- For `N → ∞`, both `(1 - (M₀ + 1)/(2N))^r` and `(1 + 1/(2N))^r` tend to `1`. -/
private theorem exists_nat_box_ratio_close (r : ℕ) {M₀ ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ M₀ + 1 ≤ 2 * (N : ℝ) ∧
      |((2 * (N : ℝ) - M₀ - 1) / (2 * (N : ℝ))) ^ r - 1| < ε ∧
      |((2 * (N : ℝ) + 1) / (2 * (N : ℝ))) ^ r - 1| < ε := by
  have h1 : Tendsto (fun N : ℕ => ((2 * (N : ℝ) - M₀ - 1) / (2 * (N : ℝ))) ^ r) atTop (𝓝 1) := by
    have hbase : Tendsto (fun N : ℕ => (2 * (N : ℝ) - M₀ - 1) / (2 * (N : ℝ))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun N : ℕ => 1 - (M₀ + 1) / (2 * (N : ℝ))) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
      rw [sub_zero] at h0
      refine h0.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun N hN => ?_)
      have hN' : (2 * (N : ℝ)) ≠ 0 := by positivity
      field_simp [hN']
      ring
    simpa only [one_pow] using hbase.pow r
  have h2 : Tendsto (fun N : ℕ => ((2 * (N : ℝ) + 1) / (2 * (N : ℝ))) ^ r) atTop (𝓝 1) := by
    have hbase : Tendsto (fun N : ℕ => (2 * (N : ℝ) + 1) / (2 * (N : ℝ))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun N : ℕ => 1 + 1 / (2 * (N : ℝ))) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
      rw [add_zero] at h0
      refine h0.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun N hN => ?_)
      have hN' : (2 * (N : ℝ)) ≠ 0 := by positivity
      field_simp [hN']
    simpa only [one_pow] using hbase.pow r
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 h1 ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 h2 ε hε
  let N : ℕ := max (max N₁ N₂) (max 1 ⌈(M₀ + 1) / 2⌉₊)
  have hN0 : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) (le_max_right _ _))
  have hNM : M₀ + 1 ≤ 2 * (N : ℝ) := by
    have hle : (⌈(M₀ + 1) / 2⌉₊ : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.2 (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith [Nat.le_ceil ((M₀ + 1) / 2)]
  refine ⟨N, hN0, hNM, ?_, ?_⟩
  · simpa [Real.dist_eq] using hN₁ N (le_trans (le_max_left _ _) (le_max_left _ _))
  · simpa [Real.dist_eq] using hN₂ N (le_trans (le_max_right _ _) (le_max_left _ _))

/-- Measure of the preimage of a finite subset of the range of an additive-target homomorphism
`p : A → E` (`p (a * b) = p a + p b`) whose kernel `{a | p a = 0}` is open in `A`. -/
private theorem measure_preimage_finset_addHom {A E : Type*} [Group A] [AddCommGroup E]
    [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] (p : A → E) (hp1 : p 1 = 0)
    (hpmul : ∀ a b, p (a * b) = p a + p b)
    (hKo : IsOpen {a : A | p a = 0})
    (F : Finset E) (hF : ∀ e ∈ F, ∃ a : A, p a = e) :
    (Measure.haar : Measure A) (p ⁻¹' (F : Set E)) =
      (F.card : ℝ≥0∞) * (Measure.haar : Measure A) {a : A | p a = 0} := by
  classical
  have hpinv : ∀ a : A, p a⁻¹ = -p a := fun a => by
    have h := hpmul a⁻¹ a; rw [inv_mul_cancel, hp1] at h; exact eq_neg_of_add_eq_zero_left h.symm
  let s : E → A := fun e => if h : e ∈ F then (hF e h).choose else 1
  have hsp : ∀ e ∈ F, p (s e) = e := fun e he => by
    simp only [s, he, ↓reduceDIte]; exact (hF e he).choose_spec
  have hEq : p ⁻¹' (F : Set E) = ⋃ e ∈ F, (fun t : A => s e * t) '' {a : A | p a = 0} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro ha
      refine ⟨p a, ha, (s (p a))⁻¹ * a, ?_, mul_inv_cancel_left _ _⟩
      rw [hpmul, hpinv, hsp (p a) ha, neg_add_cancel]
    · rintro ⟨e, he, t, ht, rfl⟩
      rw [hpmul, hsp e he, ht, add_zero]
      exact he
  rw [hEq, measure_biUnion_finset]
  · calc ∑ e ∈ F, (Measure.haar : Measure A) ((fun t : A => s e * t) '' {a : A | p a = 0})
        = ∑ _e ∈ F, (Measure.haar : Measure A) {a : A | p a = 0} := by
          refine Finset.sum_congr rfl fun e _ => ?_
          have himg : (fun t : A => s e * t) '' {a : A | p a = 0} =
              (fun t : A => (s e)⁻¹ * t) ⁻¹' {a : A | p a = 0} := by
            ext x; simp
          rw [himg, measure_preimage_mul]
      _ = (F.card : ℝ≥0∞) * (Measure.haar : Measure A) {a : A | p a = 0} := by
          rw [Finset.sum_const, nsmul_eq_mul]
  · intro e₁ he₁ e₂ he₂ hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, h⟩
    have hp := congrArg p h
    rw [hpmul, hpmul, hsp e₁ he₁, hsp e₂ he₂, ht₁, ht₂, add_zero, add_zero] at hp
    exact hne hp.symm
  · intro e _
    exact ((Homeomorph.mulLeft (s e)).isOpenMap _ hKo).measurableSet

/-- Fibre integral of the product of two box cutoffs along `A` for a `ℤ`-basis `b` of `H(A)`. -/
private theorem lattice_box_fibre_integral {M E : Type*} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [LocallyCompactSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] {A : Subgroup M} (hA : IsClosed (A : Set M))
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : M → E) (hH1 : H 1 = 0) (hHmul : ∀ x y, H (x * y) = H x + H y)
    (hHcont : Continuous H) (hker_open : IsOpen {a : ↥A | H a = 0})
    (hker_compact : IsCompact {a : ↥A | H a = 0})
    {r : ℕ} (b : Basis (Fin r) ℝ E)
    (hb_mem : ∀ k : Fin r → ℤ, ∃ a : ↥A, H a = ∑ i, (k i : ℝ) • b i)
    (hb_int : ∀ a : ↥A, ∀ i : Fin r, ∃ k : ℤ, b.repr (H a) i = (k : ℝ))
    {N : ℕ} {M₀ : ℝ} (hNM : M₀ + 1 ≤ 2 * (N : ℝ)) (x g : M)
    (hg : ∀ i : Fin r, |b.repr (H g) i| ≤ M₀) :
    letI : LocallyCompactSpace ↥A := hA.locallyCompactSpace
    let η : M → ℝ := (H ⁻¹' {e : E | ∀ i : Fin r, |b.repr e i| ≤ N}).indicator 1
    let f : ↥A → ℝ := fun a => η ((a : M) * x) * η (g⁻¹ * ((a : M) * x))
    Integrable f Measure.haar ∧
    (2 * (N : ℝ) - M₀ - 1) ^ r * (Measure.haar : Measure ↥A).real {a : ↥A | H a = 0} ≤
      ∫ a : ↥A, f a ∂Measure.haar ∧
    ∫ a : ↥A, f a ∂Measure.haar ≤
      (2 * (N : ℝ) + 1) ^ r * (Measure.haar : Measure ↥A).real {a : ↥A | H a = 0} := by
  classical
  have : LocallyCompactSpace ↥A := hA.locallyCompactSpace
  have hHinv : ∀ m : M, H m⁻¹ = -H m := fun m => by
    have h := hHmul m⁻¹ m; rw [inv_mul_cancel, hH1] at h; exact eq_neg_of_add_eq_zero_left h.symm
  let B_N : Set E := {e : E | ∀ i : Fin r, |b.repr e i| ≤ N}
  let η : M → ℝ := (H ⁻¹' B_N).indicator 1
  let y : Fin r → ℝ := fun i => b.repr (H x) i
  let z : Fin r → ℝ := fun i => b.repr (H g) i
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
  have hFE_range : ∀ e ∈ FE, ∃ a : ↥A, H a = e := by
    intro e he
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 he
    exact (hb_mem k).imp fun a ha => ha
  let S_A : Set ↥A := (fun a : ↥A => H a) ⁻¹' (FE : Set E)
  have hprod_eq : (fun a : ↥A => η ((a : M) * x) * η (g⁻¹ * ((a : M) * x))) = S_A.indicator 1 := by
    funext a
    have ha_mem : a ∈ S_A ↔ H ((a : M) * x) ∈ B_N ∧ H (g⁻¹ * ((a : M) * x)) ∈ B_N := by
      simp only [S_A, Set.mem_preimage, Finset.mem_coe, FE, Finset.mem_image]
      constructor
      · rintro ⟨k, hk, hka⟩
        have hk' := (hFk_mem k).1 hk
        have hrep : ∀ i, b.repr (H a) i = (k i : ℝ) := fun i => by rw [← hka, hrepr_sum]
        refine ⟨fun i => ?_, fun i => ?_⟩
        · rw [hHmul, map_add, add_apply, hrep i]; exact (hk' i).1
        · rw [hHmul, hHmul, hHinv, map_add, map_add, map_neg, add_apply, add_apply,
            _root_.neg_apply, hrep i]
          have : -(b.repr (H g) i) + ((k i : ℝ) + b.repr (H x) i) =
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
          have : -(b.repr (H g) i) + ((k i : ℝ) + b.repr (H x) i) =
              (k i : ℝ) + y i - z i := by dsimp [y, z]; ring
          rw [this] at h2i
          exact ⟨h1i, h2i⟩
        · conv_rhs => rw [← b.sum_repr (H a)]
          exact Finset.sum_congr rfl fun i _ => by rw [hk i]
    by_cases h1 : H ((a : M) * x) ∈ B_N <;> by_cases h2 : H (g⁻¹ * ((a : M) * x)) ∈ B_N
    · have hm : a ∈ S_A := ha_mem.2 ⟨h1, h2⟩; simp [η, h1, h2, hm]
    · have hm : a ∉ S_A := fun h => h2 (ha_mem.1 h).2; simp [η, h1, h2, hm]
    · have hm : a ∉ S_A := fun h => h1 (ha_mem.1 h).1; simp [η, h1, h2, hm]
    · have hm : a ∉ S_A := fun h => h1 (ha_mem.1 h).1; simp [η, h1, h2, hm]
  have hSA_meas : MeasurableSet S_A := by
    have : S_A = ⋃ e ∈ FE, (fun a : ↥A => H a) ⁻¹' {e} := by ext a; simp [S_A]
    rw [this]
    exact Finset.measurableSet_biUnion FE fun e _ =>
      (isClosed_singleton.preimage (hHcont.comp continuous_subtypeVal)).measurableSet
  have hmeas_SA : (Measure.haar : Measure ↥A) S_A =
      (Fk.card : ℝ≥0∞) * (Measure.haar : Measure ↥A) {a : ↥A | H a = 0} := by
    rw [← hFE_card]
    exact measure_preimage_finset_addHom (fun a : ↥A => H a) hH1 (fun a b => hHmul a b)
      hker_open FE hFE_range
  have hSA_fin : (Measure.haar : Measure ↥A) S_A < ∞ := by
    rw [hmeas_SA]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hker_compact.measure_lt_top
  have hint : Integrable (S_A.indicator (1 : ↥A → ℝ)) Measure.haar :=
    (integrable_indicator_iff hSA_meas).2 (integrableOn_const (hs := hSA_fin.ne))
  have hint_val : ∫ a : ↥A, η ((a : M) * x) * η (g⁻¹ * ((a : M) * x)) ∂Measure.haar =
      (Fk.card : ℝ) * (Measure.haar : Measure ↥A).real {a : ↥A | H a = 0} := by
    rw [hprod_eq, integral_indicator_one hSA_meas, Measure.real, hmeas_SA,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
  have hA₀_nn : 0 ≤ (Measure.haar : Measure ↥A).real {a : ↥A | H a = 0} := ENNReal.toReal_nonneg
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
  · have hi : b i ∈ Λ := by
      rw [hb_eq i]
      exact (bZ (eFin.symm i)).property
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

/-! ## 4. Main theorem: `IsSquareIntegrableMod A ω → WeaklyContainedIn ω (leftRegular M)` -/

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
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)]
  · simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    change ∫⁻ x : M, ‖Ψ x‖ₑ ^ 2 ∂Measure.haar < ∞
    have hmeas_sq : Measurable fun x : M => ‖Ψ x‖ₑ ^ 2 := hΨ_meas.eNorm.pow_const 2
    rw [hmW.lintegral_eq_of_measurable hA.isClosedEmbedding_subtypeVal hmeas_sq,
      lintegral_map (measurable_lintegral_fibre hA.isClosedEmbedding_subtypeVal hmeas_sq)
        (normalQuotHomeomorph A).continuous.measurable,
      lintegral_smul_measure]
    have hfib_le : ∀ q : M ⧸ A,
        ∫⁻ a : ↥A, ‖Ψ ((a : M) * CosetSpace.out A.subtype (normalQuotHomeomorph A q))‖ₑ ^ 2
          ∂Measure.haar ≤
          ENNReal.ofReal (c_N ^ 2 * C_fib) * ‖hχ.normCoeffMod v v q‖ₑ ^ 2 := fun q => by
      have heq : normalQuotHomeomorph A q = CosetSpace.mk A.subtype (Quotient.out q) := by
        conv_lhs => rw [← Quotient.out_eq q]; exact normalQuotHomeomorph_mk A (Quotient.out q)
      have hf_eq :
          ∫⁻ a : ↥A,
            ‖Ψ ((a : M) * CosetSpace.out A.subtype (CosetSpace.mk A.subtype (Quotient.out q)))‖ₑ ^ 2
            ∂Measure.haar =
          ∫⁻ a : ↥A, ‖Ψ ((a : M) * Quotient.out q)‖ₑ ^ 2 ∂Measure.haar :=
        lintegral_fibre_out_mk A.subtype (Measure.haar : Measure ↥A)
          (fun x => ‖Ψ x‖ₑ ^ 2) (Quotient.out q)
      rw [heq, hf_eq]
      let x := Quotient.out q
      have hnorm : ∀ a : ↥A, ‖Ψ ((a : M) * x)‖ₑ ^ 2 =
          ENNReal.ofReal (c_N ^ 2 * η ((a : M) * x) ^ 2) *
            ‖hχ.normCoeffMod v v q‖ₑ ^ 2 := fun a => by
        have h1 : ‖⟪ω.ρ ((a : M) * x) v, v⟫_ℂ‖ = hχ.normCoeffMod v v q := by
          have ha_conj : (a : M) * x = x * (x⁻¹ * (a : M) * x) := by group
          have ha' : x⁻¹ * (a : M) * x ∈ A := by
            simpa only [inv_inv] using ‹A.Normal›.conj_mem _ a.property x⁻¹
          have hnorm_eq : ‖⟪ω.ρ ((a : M) * x) v, v⟫_ℂ‖ = ‖⟪ω.ρ x v, v⟫_ℂ‖ := by
            rw [ha_conj]
            obtain ⟨ψ, hψ⟩ := hχ
            have hact : ω.ρ (x⁻¹ * (a : M) * x) v = (ψ ⟨_, ha'⟩ : ℂ) • v := hψ ⟨_, ha'⟩ v
            have hmul : ω.ρ (x * (x⁻¹ * (a : M) * x)) v = ω.ρ x (ω.ρ (x⁻¹ * (a : M) * x) v) := by
              rw [map_mul]; rfl
            have hzu : ‖(ψ ⟨_, ha'⟩ : ℂ)‖ = 1 := by
              have hsq : Complex.normSq (ψ ⟨_, ha'⟩ : ℂ) = 1 := by
                have hc : ((Complex.normSq (ψ ⟨_, ha'⟩ : ℂ) : ℝ) : ℂ) = 1 := by
                  rw [← Complex.mul_conj]
                  exact (ψ ⟨_, ha'⟩).property.2
                exact_mod_cast hc
              rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hsq, Real.sqrt_one]
            rw [hmul, hact, map_smul, inner_smul_left, norm_mul, RCLike.norm_conj,
              hzu, one_mul]
          rw [hnorm_eq]
          conv_rhs => rw [← Quotient.out_eq q]
          rw [hχ.normCoeffMod_mk]
          rfl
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
    have hL_fin : ∫⁻ q : M ⧸ A, ‖hχ.normCoeffMod v v q‖ₑ ^ 2 ∂Measure.haar < ∞ := by
      have h2 := hL.eLpNorm_lt_top
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)] at h2
      · simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h2
      · exact hL.aestronglyMeasurable
    refine ENNReal.mul_lt_top hcWtop.lt_top ?_
    calc ∫⁻ q : M ⧸ A,
            ∫⁻ a : ↥A, ‖Ψ ((a : M) * CosetSpace.out A.subtype (normalQuotHomeomorph A q))‖ₑ ^ 2
            ∂Measure.haar ∂Measure.haar
        ≤ ∫⁻ q : M ⧸ A,
            ENNReal.ofReal (c_N ^ 2 * C_fib) * ‖hχ.normCoeffMod v v q‖ₑ ^ 2 ∂Measure.haar :=
          lintegral_mono hfib_le
      _ = ENNReal.ofReal (c_N ^ 2 * C_fib) *
            ∫⁻ q : M ⧸ A, ‖hχ.normCoeffMod v v q‖ₑ ^ 2 ∂Measure.haar :=
          lintegral_const_mul _
            ((hχ.continuous_normCoeffMod ω.strongCont v v).measurable.eNorm.pow_const 2)
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL_fin
  · exact hΨ_meas.aestronglyMeasurable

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
      rw [ω.isUnitary.inner_map_left, inv_inv]
      rfl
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
/-- Cauchy–Schwarz bound on `∫_{M/A} ‖prodCoeffMod v (ω g v) v q‖ dq` from polarized Schur
orthogonality. -/
private theorem integral_norm_prodCoeffMod_le {A : Subgroup M} [A.Normal]
    [MeasurableSpace (M ⧸ A)] {μ : Measure (M ⧸ A)} {ω : UnitaryRep M}
    (hχ : ω.toContRepresentation.HasUnitaryCentralCharacter A) {d₀ : ℝ}
    (hL : ∀ u w : ω.H, MemLp (hχ.normCoeffMod u w) 2 μ)
    (v : ω.H)
    (hpol : ∀ u₁ u₂ : ω.H,
      ∫ q : M ⧸ A, prodCoeffMod (A := A) v u₁ u₂ q ∂μ =
        ((‖v‖ ^ 2 / d₀ : ℝ) : ℂ) * ⟪u₁, u₂⟫_ℂ) (g : M) :
    ∫ q : M ⧸ A, ‖prodCoeffMod (A := A) v (ω.ρ g v) v q‖ ∂μ ≤
      ‖v‖ ^ 2 * ‖v‖ ^ 2 / d₀ := by
  have hnorm_eq : (fun q => ‖prodCoeffMod (A := A) v (ω.ρ g v) v q‖) =
      fun q => hχ.normCoeffMod v (ω.ρ g v) q * hχ.normCoeffMod v v q :=
    funext (norm_prodCoeffMod_eq hχ v (ω.ρ g v) v)
  rw [hnorm_eq]
  have hsq_int : ∀ u : ω.H, ∫ q : M ⧸ A, hχ.normCoeffMod v u q ^ 2 ∂μ =
      ‖v‖ ^ 2 * ‖u‖ ^ 2 / d₀ := fun u => by
    have h1 := hpol u u
    have hpt : (fun q => prodCoeffMod (A := A) v u u q) =
        fun q => ((hχ.normCoeffMod v u q ^ 2 : ℝ) : ℂ) := funext fun q => by
      induction q using QuotientGroup.induction_on with | H x =>
      rw [prodCoeffMod_mk hχ, hχ.normCoeffMod_mk, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]; rfl
    rw [hpt, integral_complex_ofReal, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ((∫ q : M ⧸ A, hχ.normCoeffMod v u q ^ 2 ∂μ : ℝ) : ℂ) =
        ((‖v‖ ^ 2 * ‖u‖ ^ 2 / d₀ : ℝ) : ℂ) := by
      rw [h1]
      change ((‖v‖ ^ 2 / d₀ : ℝ) : ℂ) * ((‖u‖ : ℝ) : ℂ) ^ 2 = _
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
      congr 1; ring
    exact Complex.ofReal_injective h2
  have hi1 : Integrable (fun q => hχ.normCoeffMod v (ω.ρ g v) q ^ 2) μ := by
    have hm := (hL v (ω.ρ g v)).integrable_mul (hL v (ω.ρ g v))
    exact hm.congr (.of_forall fun q => (sq _).symm)
  have hi2 : Integrable (fun q => hχ.normCoeffMod v v q ^ 2) μ := by
    have hm := (hL v v).integrable_mul (hL v v)
    exact hm.congr (.of_forall fun q => (sq _).symm)
  have hle_am : ∀ q : M ⧸ A, hχ.normCoeffMod v (ω.ρ g v) q * hχ.normCoeffMod v v q ≤
      (hχ.normCoeffMod v (ω.ρ g v) q ^ 2 + hχ.normCoeffMod v v q ^ 2) / 2 := fun q => by
    nlinarith [sq_nonneg (hχ.normCoeffMod v (ω.ρ g v) q - hχ.normCoeffMod v v q)]
  have hprod_int : Integrable (fun q => hχ.normCoeffMod v (ω.ρ g v) q * hχ.normCoeffMod v v q)
      μ :=
    ((hL v (ω.ρ g v)).integrable_mul (hL v v)).congr (.of_forall fun _ => rfl)
  calc ∫ q : M ⧸ A, hχ.normCoeffMod v (ω.ρ g v) q * hχ.normCoeffMod v v q ∂μ
      ≤ ∫ q : M ⧸ A, (hχ.normCoeffMod v (ω.ρ g v) q ^ 2 + hχ.normCoeffMod v v q ^ 2) / 2
          ∂μ :=
        integral_mono hprod_int ((hi1.add hi2).div_const 2) hle_am
    _ = (∫ q : M ⧸ A, hχ.normCoeffMod v (ω.ρ g v) q ^ 2 ∂μ +
          ∫ q : M ⧸ A, hχ.normCoeffMod v v q ^ 2 ∂μ) / 2 := by
        rw [integral_div, integral_add hi1 hi2]
    _ = ‖v‖ ^ 2 * ‖v‖ ^ 2 / d₀ := by
        have hnorm : ‖ω.ρ g v‖ = ‖v‖ := ω.isUnitary.norm_map g v
        rw [hsq_int (ω.ρ g v), hsq_int v, hnorm]; ring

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
    have heq : eA q = CosetSpace.mk A.subtype (Quotient.out q) := by
      conv_lhs => rw [← Quotient.out_eq q]; exact normalQuotHomeomorph_mk A (Quotient.out q)
    have hf_eq :
        ∫ a : ↥A,
          star (Ψ (g⁻¹ * ((a : M) *
            CosetSpace.out A.subtype (CosetSpace.mk A.subtype (Quotient.out q))))) *
          Ψ ((a : M) * CosetSpace.out A.subtype (CosetSpace.mk A.subtype (Quotient.out q)))
          ∂Measure.haar =
        ∫ a : ↥A,
          star (Ψ (g⁻¹ * ((a : M) * Quotient.out q))) * Ψ ((a : M) * Quotient.out q)
          ∂Measure.haar :=
      integral_fibre_out_mk A.subtype (Measure.haar : Measure ↥A)
        (fun x => star (Ψ (g⁻¹ * x)) * Ψ x) (Quotient.out q)
    rw [heq, hf_eq]
    rw [integral_congr_ae (.of_forall fun a => star_cutoff_mul_cutoff hχ v c_N η g q a)]
    rw [integral_mul_const, integral_complex_ofReal, integral_const_mul]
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
    have h2 : Integrable (fun q : M ⧸ A => (cW.toReal : ℂ) * (∫ a : ↥A,
        star (Ψ (g⁻¹ * ((a : M) * CosetSpace.out A.subtype (eA q)))) *
          Ψ ((a : M) * CosetSpace.out A.subtype (eA q)) ∂Measure.haar)) Measure.haar := by
      have hm1 : Integrable (fun q : M ⧸ A => ∫ a : ↥A,
          star (Ψ (g⁻¹ * ((a : M) * CosetSpace.out A.subtype (eA q)))) *
            Ψ ((a : M) * CosetSpace.out A.subtype (eA q)) ∂Measure.haar) (cW • Measure.haar) :=
        eA.measurableEmbedding.integrable_map_iff.1 hweil.2.1
      exact ((integrable_smul_measure hcW0 hcWtop).1 hm1).const_mul _
    exact h2.congr (.of_forall hfib_eq)
  have hsub_eq : ∀ q : M ⧸ A,
      ((α_norm⁻¹ * cW.toReal : ℝ) : ℂ) * prodCoeffMod (A := A) v (ω.ρ g v) v q -
        ((cW.toReal * c_N ^ 2 * F_int q : ℝ) : ℂ) * prodCoeffMod (A := A) v (ω.ρ g v) v q =
      (((α_norm⁻¹ * cW.toReal) * (1 - F_int q / V_box) : ℝ) : ℂ) *
        prodCoeffMod (A := A) v (ω.ρ g v) v q := fun q => by
    rw [← sub_mul]
    congr 1
    rw [hcN_sq]
    push_cast
    have hVne : (V_box : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hV_pos.ne'
    have hαne : (α_norm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα_pos.ne'
    field_simp [hVne, hαne]
  rw [htarget, hI_val, ← integral_sub hint1 hint2]
  simp_rw [hsub_eq]
  have hcs := integral_norm_prodCoeffMod_le hχ hL v hpol g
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
regular representation**: if `M` is unimodular, `A ≤ M` is closed and normal, and `H : M → E` is a
continuous homomorphism into a finite-dimensional real normed space such that `ker(H|_A)` is
compact open in `A` and `H(A)` is a full-rank `ℤ`-lattice in `E`, then every representation `ω`
of `M` that is square-integrable modulo `A` satisfies `WeaklyContainedIn ω (leftRegular M)`.

Unified: no field is involved. -/
theorem IsSquareIntegrableMod.weaklyContainedIn_leftRegular
    [(Measure.haar : Measure M).IsMulRightInvariant]
    {A : Subgroup M} [A.Normal] (hA : IsClosed (A : Set M))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : M → E) (hH1 : H 1 = 0) (hHmul : ∀ x y, H (x * y) = H x + H y)
    (hHcont : Continuous H)
    (hker_open : IsOpen {a : ↥A | H a = 0})
    (hker_compact : IsCompact {a : ↥A | H a = 0})
    (Λ : AddSubgroup E) (hΛ : ∀ e : E, e ∈ Λ ↔ ∃ a : ↥A, H a = e)
    (hdisc : DiscreteTopology Λ.toIntSubmodule)
    (hspan : Submodule.span ℝ (Λ.toIntSubmodule : Set E) = ⊤)
    {ω : UnitaryRep M} (hω : IsSquareIntegrableMod A ω) :
    WeaklyContainedIn ω (leftRegular M) := by
  classical
  -- Step 1: set up Borel σ-algebra on `M ⧸ A`, unimodularity, Weil measure, and lattice basis.
  borelize (M ⧸ A)
  have : IsClosed (A : Set M) := hA
  have : LocallyCompactSpace ↥A := hA.locallyCompactSpace
  have : SecondCountableTopology ↥A := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology (M ⧸ A) :=
    TopologicalSpace.Quotient.secondCountableTopology QuotientGroup.isOpenMap_coe
  have hHinv : ∀ x : M, H x⁻¹ = -H x := fun x => by
    have h := hHmul x⁻¹ x; rw [inv_mul_cancel, hH1] at h; exact eq_neg_of_add_eq_zero_left h.symm
  let A₀ : Subgroup ↥A :=
    { carrier := {a : ↥A | H a = 0}
      mul_mem' := fun ha hb => by change H ((_ : M) * _) = 0; rw [hHmul, ha, hb, add_zero]
      one_mem' := hH1
      inv_mem' := fun ha => by change H (_ : M)⁻¹ = 0; rw [hHinv, ha, neg_zero] }
  have hH_conj : ∀ (m : M) (a : ↥A), a ∈ A₀ → (MulAut.conjNormal m a : ↥A) ∈ A₀ := fun m a ha => by
    change H (m * (a : M) * m⁻¹) = 0
    rw [hHmul, hHmul, hHinv, ha, add_zero, add_neg_cancel]
  obtain ⟨hA_right, hQ_right, cW, hcW0, hcWtop, hmW⟩ :=
    exists_weil_and_unimodular A hA (A₀ := A₀) hker_open hker_compact hH_conj
  have : (Measure.haar : Measure ↥A).IsMulRightInvariant := hA_right
  have : (Measure.haar : Measure (M ⧸ A)).IsMulRightInvariant := hQ_right
  obtain ⟨r, b, hb_mem, hb_int⟩ := exists_lattice_basis Λ hdisc hspan
  -- Step 2: fix `v`, compact `Q`, `ε > 0`; get polarized Schur orthogonality and box size `N`.
  intro v Q hQ ε hε
  by_cases hv : v = 0
  · subst hv; exact ⟨0, Fin.elim0, fun _ _ => by simpa using hε⟩
  obtain ⟨hχ, d₀, hd₀, hL, hpol⟩ := exists_integral_prodCoeffMod_eq hA hω hv
  have hQ_bd : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ g ∈ Q, ∀ i : Fin r, |b.repr (H g) i| ≤ M₀ := by
    let f : M → ℝ := fun g => ∑ i : Fin r, |b.repr (H g) i|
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
  have hA₀_pos : 0 < (Measure.haar : Measure ↥A).real {a : ↥A | H a = 0} :=
    ENNReal.toReal_pos (hker_open.measure_pos _ ⟨1, hH1⟩).ne' hker_compact.measure_lt_top.ne
  have hcW_pos : 0 < cW.toReal := ENNReal.toReal_pos hcW0 hcWtop
  set α_norm : ℝ := cW.toReal * (‖v‖ ^ 2 / d₀)
  have hα_pos : 0 < α_norm := by positivity
  set V_box : ℝ := (Measure.haar : Measure ↥A).real {a : ↥A | H a = 0} * (2 * (N : ℝ)) ^ r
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
  let η : M → ℝ := (H ⁻¹' B_N).indicator 1
  have hη_meas : Measurable η :=
    measurable_one.indicator (hBN_closed.preimage hHcont).measurableSet
  have hfib_all : ∀ (x g : M), (∀ i : Fin r, |b.repr (H g) i| ≤ M₀) →
      Integrable (fun a : ↥A => η ((a : M) * x) * η (g⁻¹ * ((a : M) * x))) Measure.haar ∧
      (2 * (N : ℝ) - M₀ - 1) ^ r * (Measure.haar : Measure ↥A).real {a : ↥A | H a = 0} ≤
        ∫ a : ↥A, η ((a : M) * x) * η (g⁻¹ * ((a : M) * x)) ∂Measure.haar ∧
      ∫ a : ↥A, η ((a : M) * x) * η (g⁻¹ * ((a : M) * x)) ∂Measure.haar ≤
        (2 * (N : ℝ) + 1) ^ r * (Measure.haar : Measure ↥A).real {a : ↥A | H a = 0} :=
    fun x g hg => lattice_box_fibre_integral hA H hH1 hHmul hHcont hker_open hker_compact b
      (fun k => (hΛ _).1 (hb_mem k)) (fun a => hb_int (H a) ((hΛ _).2 ⟨a, rfl⟩)) hNM x g hg
  let Ψ : M → ℂ := fun x => (c_N : ℂ) * (η x : ℂ) * ⟪ω.ρ x v, v⟫_ℂ
  have hΨ_memLp : MemLp Ψ 2 (Measure.haar : Measure M) := by
    refine memLp_cutoff_coeff hA hcWtop hmW hχ (hL v v) (c_N := c_N)
      (C_fib := (2 * (N : ℝ) + 1) ^ r * (Measure.haar : Measure ↥A).real {a : ↥A | H a = 0})
      (Real.sqrt_nonneg _)
      hη_meas (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) fun x => ?_
    have hg1 : ∀ i : Fin r, |b.repr (H 1) i| ≤ M₀ := fun i => by
      rw [hH1, map_zero, zero_apply, abs_zero]; exact hM₀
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
          ((Measure.haar : Measure ↥A).real {a : ↥A | H a = 0} * (2 * (N : ℝ)) ^ r) =
          (2 * (N : ℝ) - M₀ - 1) ^ r * (Measure.haar : Measure ↥A).real {a : ↥A | H a = 0} *
            (2 * (N : ℝ)) ^ r := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hlo (by positivity)
    have hhi' : (∫ a : ↥A, η ((a : M) * Quotient.out q) *
          η (g⁻¹ * ((a : M) * Quotient.out q)) ∂Measure.haar) / V_box ≤
        ((2 * (N : ℝ) + 1) / (2 * (N : ℝ))) ^ r := by
      dsimp only [V_box]
      rw [div_pow, div_le_div_iff₀ hV_pos (by positivity)]
      have : (2 * (N : ℝ) + 1) ^ r *
          ((Measure.haar : Measure ↥A).real {a : ↥A | H a = 0} * (2 * (N : ℝ)) ^ r) =
          (2 * (N : ℝ) + 1) ^ r * (Measure.haar : Measure ↥A).real {a : ↥A | H a = 0} *
            (2 * (N : ℝ)) ^ r := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hhi (by positivity)
    have ha1 : |((2 * (N : ℝ) - M₀ - 1) / (2 * (N : ℝ))) ^ r - 1| ≤ δ := le_max_left _ _
    have ha2 : |((2 * (N : ℝ) + 1) / (2 * (N : ℝ))) ^ r - 1| ≤ δ := le_max_right _ _
    rw [abs_le] at ha1 ha2 ⊢
    exact ⟨by linarith, by linarith⟩
  have hle := norm_coeff_sub_regCoeff_le hA hcW0 hcWtop hmW hχ hd₀ hL hv hpol
    hV_pos hδ_nn hcN_sq hΨ_memLp h1_ratio_le
  calc ‖⟪ω.ρ g v, v⟫_ℂ - regCoeff Ψ g‖ ≤ δ * ‖v‖ ^ 2 := hle
    _ < (ε / ‖v‖ ^ 2) * ‖v‖ ^ 2 := mul_lt_mul_of_pos_right hδ_lt hv2
    _ = ε := div_mul_cancel₀ ε hv2.ne'

end Main

end GSpinGGP
