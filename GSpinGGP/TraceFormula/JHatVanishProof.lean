/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.JHatIdealSum
import GSpinGGP.TraceFormula.JHatTransport
import GSpinGGP.TraceFormula.LieEndStep
import GSpinGGP.TraceFormula.LieZeroFactorMeasures
import GSpinGGP.TraceFormula.OddFactorVanish

/-!
# `ĵ(O, ·)` vanishes where the odd-dimensional component is not split

For a GGP datum, `𝔤⁰ = so(W) ⊕ so(V)` is the sum of the ideals `𝔪_even`, `𝔪_odd`
(`isIdealSum_lieEven_lieOdd`), `𝔪_odd` the one of `so(W) × 0`, `0 × so(V)` attached to the
odd-dimensional space `U ∈ {W, V}`. This file proves `GGPData.JHatVanish` (`LieEndStep.lean`):
`ĵ(O, Y) = 0` for `O` a regular nilpotent orbit of `𝔤⁰` and `Y ∈ 𝔤⁰` regular semisimple whose
`U`-component has a non-split characteristic polynomial.

* `CentralizerIso.integral_fourierLie_orbitMeasure_eq_zero_of_finsum`: a vanishing statement
  `∑_{O ∈ Nil_reg} μ_O(f̂) = 0` for test functions supported in a set `Ω'` passes through an
  isomorphism of descent data to each regular nilpotent orbit of the source, when the source has
  at most one.
* `GGPData.lieSoWCentralizerIso`, `GGPData.lieSoVCentralizerIso`: `so(W) × 0` with `G(F)` is
  isomorphic, as descent data at `1`, to `(GSpin(W), so(W))` with the trace form (first
  projection), and likewise `0 × so(V)` (second projection).
* `GGPData.integral_fourierLie_orbitMeasure_lieOdd_eq_zero`: BP Astérisque 418, (3.4.6) (p. 71),
  descended to `so(U)` (`sum_regNil_orbitMeasure_fourier_soSub_eq_zero_of_not_splits`), carried to
  `𝔪_odd`.
* `GGPData.jHatVanish`: `JHatVanish` from the above and `IsIdealSum.jHat_eq_zero_of_factor`
  (Thesis §5.2 for `𝔤⁰ = so(W) ⊕ so(V)`; BP Prop 11.2.1, pp. 244–246, for the use).
-/

noncomputable section

open MeasureTheory Filter Topology Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

section Generic

variable {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A]
  [IsModuleTopology F A]
  {B : Type*} [Ring B] [Algebra F B] [TopologicalSpace B] [Module.Finite F B]
  [IsModuleTopology F B]

/-- **Algebra maps commute with the orbit charts near `0`**: `φ(e^Y X e^{-Y}) = e^{φ Y} φ(X)
e^{-φ Y}` for `Y` near `0` (where `e^{±Y} ≠ 0`, `map_expA_of_ne_zero`). -/
theorem exists_nhds_map_orbitMap [Nontrivial A] (φ : A →ₐ[F] B) :
    ∃ U ∈ 𝓝 (0 : A), ∀ X Y : A, Y ∈ U → φ (orbitMap F X Y) = orbitMap F (φ X) (φ Y) := by
  letI := isTopologicalRing_of_moduleTopology F A
  obtain ⟨Ui, hUi, hinv⟩ := expA_mul_expA_neg F (A := A)
  have hneg : (fun Y : A => -Y) ⁻¹' Ui ∈ 𝓝 (0 : A) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by rwa [neg_zero])
  have hne : ∀ Z ∈ Ui, expA F Z ≠ 0 := fun Z hZ h0 => by
    have := hinv Z hZ
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hmap : ∀ Z ∈ Ui, φ (expA F Z) = expA F (φ Z) := fun Z hZ =>
    map_expA_of_ne_zero F φ.toLinearMap (fun n => by simp) (hne Z hZ)
  refine ⟨Ui ∩ (fun Y : A => -Y) ⁻¹' Ui, inter_mem hUi hneg, fun X Y hY => ?_⟩
  unfold orbitMap
  rw [map_mul, map_mul, hmap Y hY.1, hmap (-Y) hY.2, map_neg]

namespace CentralizerIso

variable {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} {b : LinearMap.BilinForm F A}
  {G' : Subgroup Bˣ} {𝔤' : LieSubalgebra F B} {b' : LinearMap.BilinForm F B}
  {x : Aˣ} {y : Bˣ} (ι : CentralizerIso G 𝔤 b G' 𝔤' b' x y)
  (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤)

/-- **Change of variables in `μ_O(f̂)`**: `μ_{ι O}(f̂') = μ_O((f' ∘ ι)^)`, when orbit measures on
`𝔤'_y` are unique (`orbitMeasure_map`, `selfDualHaar_map`). -/
theorem integral_fourierLie_orbitMeasure_nilOrbitEquiv (ψ : NontrivialAddChar F)
    (hu' : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : B)) b' ψ O' μ →
      IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : B)) b' ψ O' ν → μ = ν)
    (O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)))
    (f' : ↥(lieCentralizer 𝔤' (y : B)) → ℂ) :
    ∫ X, fourierLie (lieCentralizer 𝔤' (y : B)) b' ψ f' X ∂(orbitMeasure
        (grpCentralizer G' y) (lieCentralizer 𝔤' (y : B)) b' ψ (ι.nilOrbitEquiv hG O)) =
      ∫ X, fourierLie (lieCentralizer 𝔤 (x : A)) b ψ (f' ∘ ι.linEquiv) X ∂(orbitMeasure
        (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O) := by
  have hc := ι.continuous_linEquiv
  have hc' := ι.continuous_linEquiv_symm
  let h : ↥(lieCentralizer 𝔤 (x : A)) ≃ₜ ↥(lieCentralizer 𝔤' (y : B)) :=
    ⟨ι.linEquiv.toEquiv, hc, hc'⟩
  let em := h.toMeasurableEquiv
  have hem : (em : ↥(lieCentralizer 𝔤 (x : A)) → ↥(lieCentralizer 𝔤' (y : B))) = ι.linEquiv :=
    rfl
  have hfour : ∀ Y, fourierLie (lieCentralizer 𝔤' (y : B)) b' ψ f' (ι.linEquiv Y) =
      fourierLie (lieCentralizer 𝔤 (x : A)) b ψ (f' ∘ ι.linEquiv) Y := fun Y => by
    unfold fourierLie fourierWRT
    rw [ι.selfDualHaar_map ψ, ← hem, integral_map_equiv em]
    simp only [hem, Function.comp_apply, ι.restrictForm_linEquiv]
  rw [ι.orbitMeasure_map hG ψ hu' O, ← hem, integral_map_equiv em]
  simp only [hem, hfour]

include hG in
/-- **Transport of a vanishing statement for the regular nilpotent orbital integrals.** If
`∑_{O' ∈ Nil_reg(𝔤'_y)} μ_{O'}(f̂') = 0` for every test function `f'` vanishing off `Ω'`, `ι`
maps `Ω` into `Ω'`, and `𝔤_x` has at most one regular nilpotent orbit, then `μ_O(f̂) = 0` for the
regular nilpotent orbit `O` of `𝔤_x` and every test function `f` vanishing off `Ω`: the regular
nilpotent orbits correspond (`nilOrbitEquiv_mem_nilReg_iff`), so the sum for `f' = f ∘ ι⁻¹` has the
single term `μ_{ι O}(f̂') = μ_O(f̂)` (`integral_fourierLie_orbitMeasure_nilOrbitEquiv`). -/
theorem integral_fourierLie_orbitMeasure_eq_zero_of_finsum (ψ : NontrivialAddChar F)
    (hG' : ∀ g ∈ G', ∀ Y ∈ 𝔤', (g : B) * Y * (↑g⁻¹ : B) ∈ 𝔤')
    (hu' : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : B)) b' ψ O' μ →
      IsOrbitMeasure (grpCentralizer G' y) (lieCentralizer 𝔤' (y : B)) b' ψ O' ν → μ = ν)
    {Ω : Set A} {Ω' : Set B} (hΩ : ∀ X ∈ lieCentralizer 𝔤 (x : A), X ∈ Ω → ι.lin X ∈ Ω')
    (hsub : (NilReg (grpCentralizer G x) (lieCentralizer 𝔤 (x : A))).Subsingleton)
    (H' : ∀ f' : ↥(lieCentralizer 𝔤' (y : B)) → ℂ, IsTestFn f' →
      (∀ Y, f' Y ≠ 0 → (Y : B) ∈ Ω') →
      ∑ᶠ O' ∈ NilReg (grpCentralizer G' y) (lieCentralizer 𝔤' (y : B)),
        ∫ X, fourierLie (lieCentralizer 𝔤' (y : B)) b' ψ f' X ∂(orbitMeasure
          (grpCentralizer G' y) (lieCentralizer 𝔤' (y : B)) b' ψ O') = 0)
    {O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 (x : A))}
    (hO : O ∈ NilReg (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)))
    (f : ↥(lieCentralizer 𝔤 (x : A)) → ℂ) (hf : IsTestFn f)
    (hfΩ : ∀ X, f X ≠ 0 → (X : A) ∈ Ω) :
    ∫ X, fourierLie (lieCentralizer 𝔤 (x : A)) b ψ f X ∂(orbitMeasure
      (grpCentralizer G x) (lieCentralizer 𝔤 (x : A)) b ψ O) = 0 := by
  have hc := ι.continuous_linEquiv
  have hc' := ι.continuous_linEquiv_symm
  let h : ↥(lieCentralizer 𝔤 (x : A)) ≃ₜ ↥(lieCentralizer 𝔤' (y : B)) :=
    ⟨ι.linEquiv.toEquiv, hc, hc'⟩
  have hf' : IsTestFn (f ∘ ι.linEquiv.symm) :=
    ⟨hf.1.comp_continuous hc', hf.2.comp_homeomorph h.symm⟩
  have hf'Ω : ∀ Y, (f ∘ ι.linEquiv.symm) Y ≠ 0 → ((Y : ↥(lieCentralizer 𝔤' (y : B))) : B) ∈ Ω' :=
    fun Y hY => by
      have e : ((ι.linEquiv (ι.linEquiv.symm Y) : ↥(lieCentralizer 𝔤' (y : B))) : B) = Y :=
        congrArg Subtype.val (ι.linEquiv.apply_symm_apply Y)
      rw [← e]
      exact hΩ _ (ι.linEquiv.symm Y).2 (hfΩ _ hY)
  have hmem : ι.nilOrbitEquiv hG O ∈ NilReg (grpCentralizer G' y) (lieCentralizer 𝔤' (y : B)) :=
    (ι.nilOrbitEquiv_mem_nilReg_iff hG hG' O).mpr hO
  have hsub' : (NilReg (grpCentralizer G' y) (lieCentralizer 𝔤' (y : B))).Subsingleton := by
    intro O₁ h₁ O₂ h₂
    obtain ⟨P₁, rfl⟩ := (ι.nilOrbitEquiv hG).surjective O₁
    obtain ⟨P₂, rfl⟩ := (ι.nilOrbitEquiv hG).surjective O₂
    rw [ι.nilOrbitEquiv_mem_nilReg_iff hG hG'] at h₁ h₂
    rw [hsub h₁ h₂]
  have := H' _ hf' hf'Ω
  rw [hsub'.eq_singleton_of_mem hmem, finsum_mem_singleton,
    ι.integral_fourierLie_orbitMeasure_nilOrbitEquiv hG ψ hu' O] at this
  have hff : (f ∘ ι.linEquiv.symm) ∘ ι.linEquiv = f := funext fun Z => by simp
  rwa [hff] at this

end CentralizerIso

end Generic

/-- **Orbit measures on `(GSpin(Q), so(Q))` are unique**: `gspin Q = F · 1 ⊕ soSub Q` with the
centre acting trivially, so the orbit charts of `soSub Q` are locally onto
(`eventually_conj_eq_orbitMap_of_commute_in`), and `IsOrbitMeasure.eq_of_eventually_conj_eq_orbitMap`
applies. -/
theorem isOrbitMeasure_unique_soSub (ψ : NontrivialAddChar F)
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {Q : QuadraticForm F U} (O : NilOrbit (GSpin Q) (soSub Q))
    {μ ν : Measure ↥(soSub Q)}
    (hμ : IsOrbitMeasure (GSpin Q) (soSub Q) (cliffTraceBilin Q) ψ O μ)
    (hν : IsOrbitMeasure (GSpin Q) (soSub Q) (cliffTraceBilin Q) ψ O ν) : μ = ν := by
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
  have hcen : ∀ Z ∈ Submodule.span F {(1 : CliffordAlgebra Q)}, ∀ a ∈ soSub Q, Commute Z a := by
    intro Z hZ a _
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hZ
    change (c • (1 : CliffordAlgebra Q)) * a = a * (c • (1 : CliffordAlgebra Q))
    simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  exact IsOrbitMeasure.eq_of_eventually_conj_eq_orbitMap
    (fun g hg Y hY => conj_mem_soSub ⟨g, hg⟩ hY)
    (fun X _ C hC _ hU => eventually_conj_eq_orbitMap_of_commute_in
      (gspin_eq_span_one_sup_soSub Q) hcen (fun _ h => h.1)
      (fun X C hC _ hU => eventually_conj_eq_orbitMap F hexp hlog X C hC hU) X C hC hU) hμ hν

namespace GGPData

variable (d : GGPData F)

/-! ## `so(W) × 0` and `(GSpin(W), so(W))` -/

theorem commute_iff_of_mem_lieSoW {X Y : d.ambient} (hX : X ∈ d.lieSoW) (hY : Y ∈ d.lieSoW) :
    X * Y = Y * X ↔ X.1 * Y.1 = Y.1 * X.1 := by
  refine ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h ?_⟩
  show X.2 * Y.2 = Y.2 * X.2
  rw [hX.2, hY.2]

/-- The first projection matches the regular semisimple elements of `so(W) × 0` and `so(W)`. -/
theorem isRegularSS_fst_iff {X : d.ambient} (hX : X ∈ d.lieSoW) :
    IsRegularSS (soSub d.QW) X.1 ↔ IsRegularSS d.lieSoW X := by
  have hss : IsSS F X.1 ↔ IsSS F X := by
    refine ⟨fun h => isSS_prod (Y := X) h ?_, fun h =>
      isSS_algHom (AlgHom.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) h⟩
    rw [hX.2]
    exact isSS_zero F
  refine and_congr hss ?_
  rw [isLieAbelian_iff_forall_commute (K := F) (A := CliffordAlgebra d.QW),
    isLieAbelian_iff_forall_commute (K := F) (A := d.ambient)]
  constructor
  · intro hab Z₁ m₁ Z₂ m₂
    obtain ⟨h₁, c₁⟩ := mem_lieCentralizer.mp m₁
    obtain ⟨h₂, c₂⟩ := mem_lieCentralizer.mp m₂
    refine (d.commute_iff_of_mem_lieSoW h₁ h₂).mpr (hab _ ?_ _ ?_)
    · exact mem_lieCentralizer.mpr ⟨h₁.1, (d.commute_iff_of_mem_lieSoW hX h₁).mp c₁⟩
    · exact mem_lieCentralizer.mpr ⟨h₂.1, (d.commute_iff_of_mem_lieSoW hX h₂).mp c₂⟩
  · intro hab M₁ m₁ M₂ m₂
    obtain ⟨h₁, c₁⟩ := mem_lieCentralizer.mp m₁
    obtain ⟨h₂, c₂⟩ := mem_lieCentralizer.mp m₂
    have s₁ : ((M₁, 0) : d.ambient) ∈ d.lieSoW := ⟨h₁, rfl⟩
    have s₂ : ((M₂, 0) : d.ambient) ∈ d.lieSoW := ⟨h₂, rfl⟩
    have k₁ : ((M₁, 0) : d.ambient) ∈ lieCentralizer d.lieSoW X :=
      mem_lieCentralizer.mpr ⟨s₁, (d.commute_iff_of_mem_lieSoW hX s₁).mpr c₁⟩
    have k₂ : ((M₂, 0) : d.ambient) ∈ lieCentralizer d.lieSoW X :=
      mem_lieCentralizer.mpr ⟨s₂, (d.commute_iff_of_mem_lieSoW hX s₂).mpr c₂⟩
    exact congrArg Prod.fst (hab _ k₁ _ k₂)

/-- **`so(W) × 0` and `(GSpin(W), so(W))` are isomorphic descent data at `1`**, for the trace
forms: `X ↦ X_W` on Lie algebras and `g ↦ g_W` (onto) on groups. -/
def lieSoWCentralizerIso :
    CentralizerIso d.G d.lieSoW d.bilin (GSpin d.QW) (soSub d.QW) (cliffTraceBilin d.QW) 1 1 where
  lin := (AlgHom.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)).toLinearMap
  bijOn := by
    refine ⟨fun Y hY => ?_, fun Y hY Z hZ h => ?_, fun M hM => ?_⟩
    · simp only [SetLike.mem_coe, mem_lieCentralizer_units_one] at hY ⊢
      exact hY.1
    · simp only [SetLike.mem_coe, mem_lieCentralizer_units_one] at hY hZ
      exact Prod.ext h (hY.2.trans hZ.2.symm)
    · simp only [SetLike.mem_coe, mem_lieCentralizer_units_one] at hM
      refine ⟨((M, 0) : d.ambient), ?_, rfl⟩
      simp only [SetLike.mem_coe, mem_lieCentralizer_units_one]
      exact ⟨hM, rfl⟩
  map_commutator := fun _ _ _ _ => rfl
  map_bilin := fun X hX Y hY => by
    rw [mem_lieCentralizer_units_one] at hX hY
    have h2 : (X * Y).2 = 0 := by simp [hX.2]
    rw [d.bilin_apply, trace_mulLeft_prod, h2, LinearMap.mulLeft_zero_eq_zero, map_zero, add_zero]
    rfl
  isNilpotent_iff := fun X hX => by
    rw [mem_lieCentralizer_units_one] at hX
    refine ⟨fun ⟨n, hn⟩ => ⟨n + 1, Prod.ext ?_ ?_⟩, fun h =>
      h.map (AlgHom.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))⟩
    · change X.1 ^ (n + 1) = 0
      rw [pow_succ, show X.1 ^ n = 0 from hn, zero_mul]
    · change X.2 ^ (n + 1) = 0
      rw [hX.2, zero_pow (Nat.succ_ne_zero n)]
  isRegularSS_iff := fun X hX => by
    rw [mem_lieCentralizer_units_one] at hX
    rw [Units.val_one, Units.val_one, lieCentralizer_one, lieCentralizer_one]
    exact d.isRegularSS_fst_iff hX
  map_orbitMap := by
    obtain ⟨U, hU, h⟩ :=
      exists_nhds_map_orbitMap (A := d.ambient) (AlgHom.fst F (CliffordAlgebra d.QW)
        (CliffordAlgebra d.QV))
    exact ⟨U, hU, fun X _ Y _ hY => h X Y hY⟩
  grp := fun u => (MulEquiv.prodUnits u).1
  grp_mapsTo := fun u hu => by
    rw [SetLike.mem_coe, grpCentralizer_one] at hu ⊢
    exact (Subgroup.mem_prod.mp hu).1
  grp_surjOn := fun v hv => by
    rw [SetLike.mem_coe, grpCentralizer_one] at hv
    refine ⟨((d.pair (⟨v, hv⟩, 1) : ↥d.G) : d.ambientˣ), ?_, ?_⟩
    · rw [SetLike.mem_coe, grpCentralizer_one]
      exact (d.pair _).2
    · ext
      rfl
  map_conj := fun _ _ _ _ => rfl

/-! ## `0 × so(V)` and `(GSpin(V), so(V))` -/

theorem commute_iff_of_mem_lieSoV {X Y : d.ambient} (hX : X ∈ d.lieSoV) (hY : Y ∈ d.lieSoV) :
    X * Y = Y * X ↔ X.2 * Y.2 = Y.2 * X.2 := by
  refine ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext ?_ h⟩
  show X.1 * Y.1 = Y.1 * X.1
  rw [hX.1, hY.1]

/-- The second projection matches the regular semisimple elements of `0 × so(V)` and `so(V)`. -/
theorem isRegularSS_snd_iff {X : d.ambient} (hX : X ∈ d.lieSoV) :
    IsRegularSS (soSub d.QV) X.2 ↔ IsRegularSS d.lieSoV X := by
  have hss : IsSS F X.2 ↔ IsSS F X := by
    refine ⟨fun h => isSS_prod (Y := X) ?_ h, fun h =>
      isSS_algHom (AlgHom.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) h⟩
    rw [hX.1]
    exact isSS_zero F
  refine and_congr hss ?_
  rw [isLieAbelian_iff_forall_commute (K := F) (A := CliffordAlgebra d.QV),
    isLieAbelian_iff_forall_commute (K := F) (A := d.ambient)]
  constructor
  · intro hab Z₁ m₁ Z₂ m₂
    obtain ⟨h₁, c₁⟩ := mem_lieCentralizer.mp m₁
    obtain ⟨h₂, c₂⟩ := mem_lieCentralizer.mp m₂
    refine (d.commute_iff_of_mem_lieSoV h₁ h₂).mpr (hab _ ?_ _ ?_)
    · exact mem_lieCentralizer.mpr ⟨h₁.2, (d.commute_iff_of_mem_lieSoV hX h₁).mp c₁⟩
    · exact mem_lieCentralizer.mpr ⟨h₂.2, (d.commute_iff_of_mem_lieSoV hX h₂).mp c₂⟩
  · intro hab M₁ m₁ M₂ m₂
    obtain ⟨h₁, c₁⟩ := mem_lieCentralizer.mp m₁
    obtain ⟨h₂, c₂⟩ := mem_lieCentralizer.mp m₂
    have s₁ : ((0, M₁) : d.ambient) ∈ d.lieSoV := ⟨rfl, h₁⟩
    have s₂ : ((0, M₂) : d.ambient) ∈ d.lieSoV := ⟨rfl, h₂⟩
    have k₁ : ((0, M₁) : d.ambient) ∈ lieCentralizer d.lieSoV X :=
      mem_lieCentralizer.mpr ⟨s₁, (d.commute_iff_of_mem_lieSoV hX s₁).mpr c₁⟩
    have k₂ : ((0, M₂) : d.ambient) ∈ lieCentralizer d.lieSoV X :=
      mem_lieCentralizer.mpr ⟨s₂, (d.commute_iff_of_mem_lieSoV hX s₂).mpr c₂⟩
    exact congrArg Prod.snd (hab _ k₁ _ k₂)

/-- **`0 × so(V)` and `(GSpin(V), so(V))` are isomorphic descent data at `1`**, for the trace
forms: `X ↦ X_V` on Lie algebras and `g ↦ g_V` (onto) on groups. -/
def lieSoVCentralizerIso :
    CentralizerIso d.G d.lieSoV d.bilin (GSpin d.QV) (soSub d.QV) (cliffTraceBilin d.QV) 1 1 where
  lin := (AlgHom.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)).toLinearMap
  bijOn := by
    refine ⟨fun Y hY => ?_, fun Y hY Z hZ h => ?_, fun M hM => ?_⟩
    · simp only [SetLike.mem_coe, mem_lieCentralizer_units_one] at hY ⊢
      exact hY.2
    · simp only [SetLike.mem_coe, mem_lieCentralizer_units_one] at hY hZ
      exact Prod.ext (hY.1.trans hZ.1.symm) h
    · simp only [SetLike.mem_coe, mem_lieCentralizer_units_one] at hM
      refine ⟨((0, M) : d.ambient), ?_, rfl⟩
      simp only [SetLike.mem_coe, mem_lieCentralizer_units_one]
      exact ⟨rfl, hM⟩
  map_commutator := fun _ _ _ _ => rfl
  map_bilin := fun X hX Y hY => by
    rw [mem_lieCentralizer_units_one] at hX hY
    have h1 : (X * Y).1 = 0 := by simp [hX.1]
    rw [d.bilin_apply, trace_mulLeft_prod, h1, LinearMap.mulLeft_zero_eq_zero, map_zero, zero_add]
    rfl
  isNilpotent_iff := fun X hX => by
    rw [mem_lieCentralizer_units_one] at hX
    refine ⟨fun ⟨n, hn⟩ => ⟨n + 1, Prod.ext ?_ ?_⟩, fun h =>
      h.map (AlgHom.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV))⟩
    · change X.1 ^ (n + 1) = 0
      rw [hX.1, zero_pow (Nat.succ_ne_zero n)]
    · change X.2 ^ (n + 1) = 0
      rw [pow_succ, show X.2 ^ n = 0 from hn, zero_mul]
  isRegularSS_iff := fun X hX => by
    rw [mem_lieCentralizer_units_one] at hX
    rw [Units.val_one, Units.val_one, lieCentralizer_one, lieCentralizer_one]
    exact d.isRegularSS_snd_iff hX
  map_orbitMap := by
    obtain ⟨U, hU, h⟩ :=
      exists_nhds_map_orbitMap (A := d.ambient) (AlgHom.snd F (CliffordAlgebra d.QW)
        (CliffordAlgebra d.QV))
    exact ⟨U, hU, fun X _ Y _ hY => h X Y hY⟩
  grp := fun u => (MulEquiv.prodUnits u).2
  grp_mapsTo := fun u hu => by
    rw [SetLike.mem_coe, grpCentralizer_one] at hu ⊢
    exact (Subgroup.mem_prod.mp hu).2
  grp_surjOn := fun v hv => by
    rw [SetLike.mem_coe, grpCentralizer_one] at hv
    refine ⟨((d.pair (1, ⟨v, hv⟩) : ↥d.G) : d.ambientˣ), ?_, ?_⟩
    · rw [SetLike.mem_coe, grpCentralizer_one]
      exact (d.pair _).2
    · ext
      rfl
  map_conj := fun _ _ _ _ => rfl

/-! ## BP (3.4.6) on the odd factor -/

/-- **BP Astérisque 418, (3.4.6) (p. 71), on `so(W) × 0`**, `dim W` odd: for the regular
nilpotent orbit `O` and a test function `f` vanishing off the regular semisimple `Y` with
`χ_{ad Y_W}` not split, `μ_O(f̂) = 0`. From the descent to `so(W)`
(`sum_regNil_orbitMeasure_fourier_soSub_eq_zero_of_not_splits`) through `lieSoWCentralizerIso`
(at most one regular nilpotent orbit, `nilReg_lieSoW_subsingleton`). -/
theorem integral_fourierLie_orbitMeasure_lieSoW_eq_zero (ψ : NontrivialAddChar F)
    (hodd : Odd d.m) {O : NilOrbit d.G d.lieSoW} (hO : O ∈ NilReg d.G d.lieSoW)
    (f : ↥d.lieSoW → ℂ) (hf : IsTestFn f)
    (hsupp : ∀ Y : ↥d.lieSoW, f Y ≠ 0 → IsRegularSS d.lieSoW (Y : d.ambient) ∧
      ¬ (adV d.QW (Y : d.ambient).1).charpoly.Splits) :
    ∫ X, fourierLie d.lieSoW d.bilin ψ f X ∂(orbitMeasure d.G d.lieSoW d.bilin ψ O) = 0 := by
  have hG : ∀ g ∈ d.G, ∀ Y ∈ d.lieSoW, (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ d.lieSoW :=
    d.isIdealSum_lieSoW_lieSoV.conj₁
  have hG' : ∀ g ∈ GSpin d.QW, ∀ Y ∈ soSub d.QW,
      (g : CliffordAlgebra d.QW) * Y * (↑g⁻¹ : CliffordAlgebra d.QW) ∈ soSub d.QW :=
    fun g hg _ hY => conj_mem_soSub ⟨g, hg⟩ hY
  let Ω : Set d.ambient := {Y | IsRegularSS d.lieSoW Y ∧ ¬ (adV d.QW Y.1).charpoly.Splits}
  let Ω' : Set (CliffordAlgebra d.QW) :=
    {Y | IsRegularSS (soSub d.QW) Y ∧ ¬ (adV d.QW Y).charpoly.Splits}
  have hΩ : ∀ X ∈ lieCentralizer d.lieSoW ((1 : d.ambientˣ) : d.ambient), X ∈ Ω →
      d.lieSoWCentralizerIso.lin X ∈ Ω' := by
    intro X hX hXΩ
    rw [mem_lieCentralizer_units_one] at hX
    exact ⟨(d.isRegularSS_fst_iff hX).mpr hXΩ.1, hXΩ.2⟩
  have key : ∀ (G₀ : Subgroup d.ambientˣ) (𝔥 : LieSubalgebra F d.ambient)
      (G₀' : Subgroup (CliffordAlgebra d.QW)ˣ) (𝔥' : LieSubalgebra F (CliffordAlgebra d.QW)),
      G₀ = grpCentralizer d.G 1 → 𝔥 = lieCentralizer d.lieSoW ((1 : d.ambientˣ) : d.ambient) →
      G₀' = grpCentralizer (GSpin d.QW) 1 →
      𝔥' = lieCentralizer (soSub d.QW) ((1 : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) →
      (∀ O' μ ν, IsOrbitMeasure G₀' 𝔥' (cliffTraceBilin d.QW) ψ O' μ →
        IsOrbitMeasure G₀' 𝔥' (cliffTraceBilin d.QW) ψ O' ν → μ = ν) →
      (∀ f' : ↥𝔥' → ℂ, IsTestFn f' → (∀ Y, f' Y ≠ 0 → (Y : CliffordAlgebra d.QW) ∈ Ω') →
        ∑ᶠ O' ∈ NilReg G₀' 𝔥', ∫ X, fourierLie 𝔥' (cliffTraceBilin d.QW) ψ f' X
          ∂(orbitMeasure G₀' 𝔥' (cliffTraceBilin d.QW) ψ O') = 0) →
      (NilReg G₀ 𝔥).Subsingleton →
      ∀ O ∈ NilReg G₀ 𝔥, ∀ f : ↥𝔥 → ℂ, IsTestFn f → (∀ X, f X ≠ 0 → (X : d.ambient) ∈ Ω) →
        ∫ X, fourierLie 𝔥 d.bilin ψ f X ∂(orbitMeasure G₀ 𝔥 d.bilin ψ O) = 0 := by
    rintro _ _ _ _ rfl rfl rfl rfl hu' H' hsub O hO f hf hfΩ
    exact d.lieSoWCentralizerIso.integral_fourierLie_orbitMeasure_eq_zero_of_finsum hG ψ hG' hu'
      hΩ hsub H' hO f hf hfΩ
  have e𝔥 : d.lieSoW = lieCentralizer d.lieSoW ((1 : d.ambientˣ) : d.ambient) := by
    rw [Units.val_one, lieCentralizer_one]
  have e𝔥' : soSub d.QW =
      lieCentralizer (soSub d.QW) ((1 : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) := by
    rw [Units.val_one, lieCentralizer_one]
  have hoddW : Odd (finrank F (Fin d.m → F)) := by rwa [Module.finrank_fin_fun]
  exact key d.G d.lieSoW (GSpin d.QW) (soSub d.QW) (grpCentralizer_one _).symm e𝔥
    (grpCentralizer_one _).symm e𝔥' (fun O' _ _ hμ hν => isOrbitMeasure_unique_soSub ψ O' hμ hν)
    (fun f' hf' hΩ' => sum_regNil_orbitMeasure_fourier_soSub_eq_zero_of_not_splits ψ d.nondeg
      hoddW f' hf' hΩ')
    (d.nilReg_lieSoW_subsingleton hodd) O hO f hf hsupp

/-- **BP Astérisque 418, (3.4.6) (p. 71), on `0 × so(V)`**, `dim V` odd (as
`integral_fourierLie_orbitMeasure_lieSoW_eq_zero`, through `lieSoVCentralizerIso`). -/
theorem integral_fourierLie_orbitMeasure_lieSoV_eq_zero (ψ : NontrivialAddChar F)
    (hodd : Odd (finrank F d.V)) {O : NilOrbit d.G d.lieSoV} (hO : O ∈ NilReg d.G d.lieSoV)
    (f : ↥d.lieSoV → ℂ) (hf : IsTestFn f)
    (hsupp : ∀ Y : ↥d.lieSoV, f Y ≠ 0 → IsRegularSS d.lieSoV (Y : d.ambient) ∧
      ¬ (adV d.QV (Y : d.ambient).2).charpoly.Splits) :
    ∫ X, fourierLie d.lieSoV d.bilin ψ f X ∂(orbitMeasure d.G d.lieSoV d.bilin ψ O) = 0 := by
  have hG : ∀ g ∈ d.G, ∀ Y ∈ d.lieSoV, (g : d.ambient) * Y * (↑g⁻¹ : d.ambient) ∈ d.lieSoV :=
    d.isIdealSum_lieSoW_lieSoV.conj₂
  have hG' : ∀ g ∈ GSpin d.QV, ∀ Y ∈ soSub d.QV,
      (g : CliffordAlgebra d.QV) * Y * (↑g⁻¹ : CliffordAlgebra d.QV) ∈ soSub d.QV :=
    fun g hg _ hY => conj_mem_soSub ⟨g, hg⟩ hY
  let Ω : Set d.ambient := {Y | IsRegularSS d.lieSoV Y ∧ ¬ (adV d.QV Y.2).charpoly.Splits}
  let Ω' : Set (CliffordAlgebra d.QV) :=
    {Y | IsRegularSS (soSub d.QV) Y ∧ ¬ (adV d.QV Y).charpoly.Splits}
  have hΩ : ∀ X ∈ lieCentralizer d.lieSoV ((1 : d.ambientˣ) : d.ambient), X ∈ Ω →
      d.lieSoVCentralizerIso.lin X ∈ Ω' := by
    intro X hX hXΩ
    rw [mem_lieCentralizer_units_one] at hX
    exact ⟨(d.isRegularSS_snd_iff hX).mpr hXΩ.1, hXΩ.2⟩
  have key : ∀ (G₀ : Subgroup d.ambientˣ) (𝔥 : LieSubalgebra F d.ambient)
      (G₀' : Subgroup (CliffordAlgebra d.QV)ˣ) (𝔥' : LieSubalgebra F (CliffordAlgebra d.QV)),
      G₀ = grpCentralizer d.G 1 → 𝔥 = lieCentralizer d.lieSoV ((1 : d.ambientˣ) : d.ambient) →
      G₀' = grpCentralizer (GSpin d.QV) 1 →
      𝔥' = lieCentralizer (soSub d.QV) ((1 : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) →
      (∀ O' μ ν, IsOrbitMeasure G₀' 𝔥' (cliffTraceBilin d.QV) ψ O' μ →
        IsOrbitMeasure G₀' 𝔥' (cliffTraceBilin d.QV) ψ O' ν → μ = ν) →
      (∀ f' : ↥𝔥' → ℂ, IsTestFn f' → (∀ Y, f' Y ≠ 0 → (Y : CliffordAlgebra d.QV) ∈ Ω') →
        ∑ᶠ O' ∈ NilReg G₀' 𝔥', ∫ X, fourierLie 𝔥' (cliffTraceBilin d.QV) ψ f' X
          ∂(orbitMeasure G₀' 𝔥' (cliffTraceBilin d.QV) ψ O') = 0) →
      (NilReg G₀ 𝔥).Subsingleton →
      ∀ O ∈ NilReg G₀ 𝔥, ∀ f : ↥𝔥 → ℂ, IsTestFn f → (∀ X, f X ≠ 0 → (X : d.ambient) ∈ Ω) →
        ∫ X, fourierLie 𝔥 d.bilin ψ f X ∂(orbitMeasure G₀ 𝔥 d.bilin ψ O) = 0 := by
    rintro _ _ _ _ rfl rfl rfl rfl hu' H' hsub O hO f hf hfΩ
    exact d.lieSoVCentralizerIso.integral_fourierLie_orbitMeasure_eq_zero_of_finsum hG ψ hG' hu'
      hΩ hsub H' hO f hf hfΩ
  have e𝔥 : d.lieSoV = lieCentralizer d.lieSoV ((1 : d.ambientˣ) : d.ambient) := by
    rw [Units.val_one, lieCentralizer_one]
  have e𝔥' : soSub d.QV =
      lieCentralizer (soSub d.QV) ((1 : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV) := by
    rw [Units.val_one, lieCentralizer_one]
  exact key d.G d.lieSoV (GSpin d.QV) (soSub d.QV) (grpCentralizer_one _).symm e𝔥
    (grpCentralizer_one _).symm e𝔥' (fun O' _ _ hμ hν => isOrbitMeasure_unique_soSub ψ O' hμ hν)
    (fun f' hf' hΩ' => sum_regNil_orbitMeasure_fourier_soSub_eq_zero_of_not_splits ψ d.nondeg_QV
      hodd f' hf' hΩ')
    (d.nilReg_lieSoV_subsingleton hodd) O hO f hf hsupp

/-- **BP Astérisque 418, (3.4.6) (p. 71), on the odd factor `𝔪_odd`**: for the regular nilpotent
orbit `O` of `𝔪_odd` and a test function `f` vanishing off the regular semisimple `Y ∈ 𝔪_odd`
with `d.oddCharpoly Y` not split, `μ_O(f̂) = 0`. -/
theorem integral_fourierLie_orbitMeasure_lieOdd_eq_zero (ψ : NontrivialAddChar F)
    {O : NilOrbit d.G d.lieOdd} (hO : O ∈ NilReg d.G d.lieOdd) (f : ↥d.lieOdd → ℂ)
    (hf : IsTestFn f)
    (hsupp : ∀ Y : ↥d.lieOdd, f Y ≠ 0 → IsRegularSS d.lieOdd (Y : d.ambient) ∧
      ¬ (d.oddCharpoly (Y : d.ambient)).Splits) :
    ∫ X, fourierLie d.lieOdd d.bilin ψ f X ∂(orbitMeasure d.G d.lieOdd d.bilin ψ O) = 0 := by
  have key : ∀ 𝔪 : LieSubalgebra F d.ambient, 𝔪 = d.lieOdd → ∀ O ∈ NilReg d.G 𝔪,
      ∀ f : ↥𝔪 → ℂ, IsTestFn f → (∀ Y : ↥𝔪, f Y ≠ 0 → IsRegularSS 𝔪 (Y : d.ambient) ∧
        ¬ (d.oddCharpoly (Y : d.ambient)).Splits) →
      ∫ X, fourierLie 𝔪 d.bilin ψ f X ∂(orbitMeasure d.G 𝔪 d.bilin ψ O) = 0 := by
    intro 𝔪 h𝔪 O hO f hf hs
    by_cases hm : Odd d.m
    · rw [d.lieOdd_of_odd hm] at h𝔪
      subst h𝔪
      refine d.integral_fourierLie_orbitMeasure_lieSoW_eq_zero ψ hm hO f hf fun Y hY => ?_
      simpa [oddCharpoly, hm] using hs Y hY
    · rw [d.lieOdd_of_not_odd hm] at h𝔪
      subst h𝔪
      have hoddV : Odd (finrank F d.V) := by
        rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
        rcases Nat.even_or_odd d.m with ⟨t, ht⟩ | ho
        · exact ⟨t + d.r, by omega⟩
        · exact absurd ho hm
      refine d.integral_fourierLie_orbitMeasure_lieSoV_eq_zero ψ hoddV hO f hf fun Y hY => ?_
      simpa [oddCharpoly, hm] using hs Y hY
  exact key _ rfl O hO f hf hsupp

/-! ## `JHatVanish` -/

/-- Semisimplicity passes to the components along `𝔤⁰ = 𝔪_even ⊕ 𝔪_odd` (the components are the
`W`- and `V`-parts, `isSS_algHom`, `isSS_prod`). -/
theorem isSS_and_of_isSS_add {a c : d.ambient} (ha : a ∈ d.lieEven) (hc : c ∈ d.lieOdd)
    (h : IsSS F (a + c)) : IsSS F a ∧ IsSS F c := by
  have h1 : IsSS F (a.1 + c.1) := by
    have := isSS_algHom (AlgHom.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) h
    simpa using this
  have h2 : IsSS F (a.2 + c.2) := by
    have := isSS_algHom (AlgHom.snd F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) h
    simpa using this
  by_cases hm : Odd d.m
  · rw [d.lieEven_of_odd hm] at ha
    rw [d.lieOdd_of_odd hm] at hc
    rw [ha.1, zero_add] at h1
    rw [hc.2, add_zero] at h2
    exact ⟨isSS_prod (Y := a) (by rw [ha.1]; exact isSS_zero F) h2,
      isSS_prod (Y := c) h1 (by rw [hc.2]; exact isSS_zero F)⟩
  · rw [d.lieEven_of_not_odd hm] at ha
    rw [d.lieOdd_of_not_odd hm] at hc
    rw [hc.1, add_zero] at h1
    rw [ha.2, zero_add] at h2
    exact ⟨isSS_prod (Y := a) h1 (by rw [ha.2]; exact isSS_zero F),
      isSS_prod (Y := c) (by rw [hc.1]; exact isSS_zero F) h2⟩

/-- **The odd component of a regular semisimple element of `𝔤⁰` is regular semisimple in
`𝔪_odd`** (`IsIdealSum.isRegularSS_sumEquiv_iff`). -/
theorem isRegularSS_lieOdd_of_isRegularSS {p : ↥d.lieEven × ↥d.lieOdd}
    (hreg : IsRegularSS d.lieZero
      ((d.isIdealSum_lieEven_lieOdd.sumEquiv p : ↥d.lieZero) : d.ambient)) :
    IsRegularSS d.lieOdd (p.2 : d.ambient) :=
  ((d.isIdealSum_lieEven_lieOdd.isRegularSS_sumEquiv_iff
    (fun _ ha _ hc hs => d.isSS_and_of_isSS_add ha hc hs) p).mp hreg).2

/-- The odd characteristic polynomial only sees the `𝔪_odd`-component. -/
theorem oddCharpoly_add_of_mem_lieEven {a : d.ambient} (ha : a ∈ d.lieEven) (c : d.ambient) :
    d.oddCharpoly (a + c) = d.oddCharpoly c := by
  unfold oddCharpoly
  split_ifs with hm
  · rw [d.lieEven_of_odd hm] at ha
    rw [Prod.fst_add, ha.1, zero_add]
  · rw [d.lieEven_of_not_odd hm] at ha
    rw [Prod.snd_add, ha.2, zero_add]

/-- **`JHatVanish` holds**: `ĵ(O, Y) = 0` for `O` a regular nilpotent orbit of `𝔤⁰` and `Y ∈ 𝔤⁰`
regular semisimple whose odd-dimensional component has a non-split characteristic polynomial.
Write `O = O_even + O_odd` (`IsIdealSum.nilOrbitEquiv`; `O_odd` is regular); on the open set `U` of
such `Y`, `ĵ(O, ·)` vanishes because `μ_{O_odd}(f̂) = 0` for test functions supported where the
`𝔪_odd`-component is regular with non-split characteristic polynomial
(`integral_fourierLie_orbitMeasure_lieOdd_eq_zero`, from BP Astérisque 418, (3.4.6), p. 71) and
`IsIdealSum.jHat_eq_zero_of_factor`. -/
theorem jHatVanish (ψ : NontrivialAddChar F) : d.JHatVanish ψ := by
  have key : ∀ (G₀ : Subgroup d.ambientˣ) (𝔥 : LieSubalgebra F d.ambient), G₀ = d.G →
      𝔥 = d.lieZero →
      (∀ O : NilOrbit G₀ 𝔥, (∃ μ, IsOrbitMeasure G₀ 𝔥 d.bilin ψ O μ) ∧
        ∃ j, IsJHat G₀ 𝔥 d.bilin ψ O j) →
      IsOpen {Z : ↥𝔥 | IsRegularSS 𝔥 (Z : d.ambient)} →
      ∀ O ∈ NilReg G₀ 𝔥, ∀ Y : ↥d.lieZero, IsRegularSS d.lieZero (Y : d.ambient) →
        ¬ (d.oddCharpoly (Y : d.ambient)).Splits →
        jHat G₀ 𝔥 d.bilin ψ O (Y : d.ambient) = 0 := by
    rintro _ _ rfl rfl hex hopen O hO Y hYreg hYns
    have h := d.isIdealSum_lieEven_lieOdd
    obtain ⟨⟨O₁, O₂⟩, rfl⟩ := h.nilOrbitEquiv.surjective O
    have hO₂ : O₂ ∈ NilReg d.G d.lieOdd := ((h.nilOrbitEquiv_mem_nilReg_iff O₁ O₂).mp hO).2
    let U : Set ↥d.lieZero :=
      {Z | IsRegularSS d.lieZero (Z : d.ambient) ∧ ¬ (d.oddCharpoly (Z : d.ambient)).Splits}
    have hU : IsOpen U :=
      hopen.inter (d.isOpen_setOf_not_splits_oddCharpoly.preimage continuous_subtypeVal)
    have hUΩ : ∀ p : ↥d.lieEven × ↥d.lieOdd, h.sumEquiv p ∈ U →
        p.2 ∈ {Y : ↥d.lieOdd | IsRegularSS d.lieOdd (Y : d.ambient) ∧
          ¬ (d.oddCharpoly (Y : d.ambient)).Splits} := by
      intro p hp
      refine ⟨d.isRegularSS_lieOdd_of_isRegularSS hp.1, ?_⟩
      have hns := hp.2
      rwa [h.coe_sumEquiv_apply, d.oddCharpoly_add_of_mem_lieEven p.1.2] at hns
    exact h.jHat_eq_zero_of_factor
      (fun _ ha _ hc => d.bilin_eq_zero_of_mem_lieEven_of_mem_lieOdd ha hc) d.bilin_lie_invariant
      d.restrictForm_lieZero_nondegenerate
      (fun X C hC _ hU => d.eventually_conj_eq_orbitMap_lieZero X C hC hU) (hex _).1
      (d.exists_isOrbitMeasure_lieEven ψ O₁) (d.exists_isOrbitMeasure_lieOdd ψ O₂) (hex _).2
      (fun f₂ hf₂ hΩ => d.integral_fourierLie_orbitMeasure_lieOdd_eq_zero ψ hO₂ f₂ hf₂ hΩ) hU
      (fun _ hZ => hZ.1) hUΩ (show Y ∈ U from ⟨hYreg, hYns⟩)
  intro O hO
  exact key _ _ (lieGrpCentralizer_zero_eq _) (lieCentralizer_zero _)
    (fun O => d.exists_isOrbitMeasure_isJHat_lieGrpCentralizer_lieZero ψ (zero_mem _)
      (isSS_zero F) O)
    (d.isOpen_setOf_isRegularSS_lieCentralizer_lieZero (zero_mem _) (isSS_zero F)) O hO

end GGPData

end GSpinGGP
