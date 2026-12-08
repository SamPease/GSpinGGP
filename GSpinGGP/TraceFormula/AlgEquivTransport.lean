/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.JHatScale

/-!
# Transport of local expansions along an isomorphism of ambient algebras

Let `Ψ : A ≃ A'` be an isomorphism of `F`-algebras matching the groups `G ⊆ Aˣ`, `G' ⊆ A'ˣ`, the
Lie algebras `𝔤 ⊆ A`, `𝔤' ⊆ A'` and the forms `b`, `b'` (for instance conjugation by an isometry
of quadratic spaces, on `SO`, `so` and `½ tr`).  Then:

* `AlgEquivData.centralizerIso`: at every `X ∈ A`, `Ψ⁻¹` is an isomorphism of descent data from
  `(Z_{G'}(Ψ X), 𝔤'_{Ψ X})` to `(Z_G(X), 𝔤_X)` (`CentralizerIso.ofSubalgebra`);
* `AlgEquivData.isRegularSS_iff`: regular semisimplicity is preserved;
* `AlgEquivData.hasGermExpansionLie`: a local expansion of `θ` at `X` gives one of `θ ∘ Ψ⁻¹` at
  `Ψ X`, when `b` is nondegenerate on `𝔤_X`, the regular set of `𝔤_X` is open and orbit measures
  on `𝔤_X` are unique (`CentralizerIso.jHat_map`);
* `AlgEquivData.isLieQuasiCharacter`: hence quasi-characters correspond;
* `AlgEquivData.isOpen_setOf_isRegularSS`: openness of the regular set of `𝔤_X` corresponds;
* `AlgEquivData.selfDualHaar_map`, `AlgEquivData.grpEquiv`: the self-dual measures and the groups
  correspond.
-/

noncomputable section

open MeasureTheory Topology Filter

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.unusedSectionVars false

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
  {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
  {A' : Type*} [Ring A'] [Algebra F A'] [TopologicalSpace A'] [Module.Finite F A']
  [IsModuleTopology F A']

private theorem lieCentralizer_units_one {B : Type*} [Ring B] [Algebra F B]
    (𝔤 : LieSubalgebra F B) : lieCentralizer 𝔤 ((1 : Bˣ) : B) = 𝔤 := by
  ext Y
  rw [mem_lieCentralizer]
  simp

private theorem mem_lieCentralizer_units_one' {B : Type*} [Ring B] [Algebra F B]
    {𝔤 : LieSubalgebra F B} {Y : B} : Y ∈ lieCentralizer 𝔤 ((1 : Bˣ) : B) ↔ Y ∈ 𝔤 := by
  rw [lieCentralizer_units_one]

private theorem grpCentralizer_one' {B : Type*} [Ring B] (G : Subgroup Bˣ) :
    grpCentralizer G 1 = G := by
  ext g
  simp [grpCentralizer, Subgroup.mem_centralizer_iff]

/-- **The data of an isomorphism of ambient algebras matching `(G, 𝔤, b)` with `(G', 𝔤', b')`.** -/
structure AlgEquivData (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A) (b : LinearMap.BilinForm F A)
    (G' : Subgroup A'ˣ) (𝔤' : LieSubalgebra F A') (b' : LinearMap.BilinForm F A') where
  /-- The algebra isomorphism. -/
  Ψ : A ≃ₐ[F] A'
  mem_G_iff : ∀ (u : Aˣ) (v : A'ˣ), (v : A') = Ψ u → (v ∈ G' ↔ u ∈ G)
  mem_𝔤_iff : ∀ Y : A, Ψ Y ∈ 𝔤' ↔ Y ∈ 𝔤
  map_b : ∀ Y Z : A, b' (Ψ Y) (Ψ Z) = b Y Z

namespace AlgEquivData

variable {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A} {b : LinearMap.BilinForm F A}
  {G' : Subgroup A'ˣ} {𝔤' : LieSubalgebra F A'} {b' : LinearMap.BilinForm F A'}
  (D : AlgEquivData G 𝔤 b G' 𝔤' b')

theorem symm_mem_𝔤_iff (Y : A') : D.Ψ.symm Y ∈ 𝔤 ↔ Y ∈ 𝔤' := by
  rw [← D.mem_𝔤_iff, AlgEquiv.apply_symm_apply]

/-- **`Ψ⁻¹` is an isomorphism of descent data** from `(Z_{G'}(Ψ X), 𝔤'_{Ψ X})` to `(Z_G(X), 𝔤_X)`
(`CentralizerIso.ofSubalgebra` for the algebra isomorphism `Ψ⁻¹`). -/
def centralizerIso (X : A) :
    CentralizerIso (lieGrpCentralizer G' (D.Ψ X)) (lieCentralizer 𝔤' (D.Ψ X)) b'
      (lieGrpCentralizer G X) (lieCentralizer 𝔤 X) b 1 1 :=
  CentralizerIso.ofSubalgebra ⊤ ⊤ D.Ψ.symm.toLinearMap D.Ψ.toLinearMap
    (fun _ _ => trivial) (fun _ _ => trivial) (map_one D.Ψ.symm)
    (fun a _ c _ => map_mul D.Ψ.symm a c)
    (fun a _ => D.Ψ.apply_symm_apply a)
    (fun a _ => D.Ψ.symm_apply_apply a)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun Y hY => by
      rw [mem_lieCentralizer_units_one'] at hY ⊢
      obtain ⟨hY𝔤, hXY⟩ := mem_lieCentralizer.mp hY
      refine mem_lieCentralizer.mpr ⟨(D.symm_mem_𝔤_iff Y).mpr hY𝔤, ?_⟩
      have h := congrArg D.Ψ.symm hXY
      simp only [map_mul, AlgEquiv.symm_apply_apply] at h
      exact h)
    (fun Y hY => by
      rw [mem_lieCentralizer_units_one'] at hY ⊢
      obtain ⟨hY𝔤, hXY⟩ := mem_lieCentralizer.mp hY
      refine mem_lieCentralizer.mpr ⟨(D.mem_𝔤_iff Y).mpr hY𝔤, ?_⟩
      change D.Ψ X * D.Ψ Y = D.Ψ Y * D.Ψ X
      rw [← map_mul, ← map_mul, hXY])
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun u hu v hv => by
      rw [grpCentralizer_one'] at hu ⊢
      have huv : (u : A') = D.Ψ v := by
        rw [hv]; exact (D.Ψ.apply_symm_apply _).symm
      refine ⟨(D.mem_G_iff v u huv).mp hu.1, ?_⟩
      have h := congrArg D.Ψ.symm hu.2
      simp only [map_mul, AlgEquiv.symm_apply_apply, huv] at h
      exact h)
    (fun v hv u hu => by
      rw [grpCentralizer_one'] at hv ⊢
      refine ⟨(D.mem_G_iff v u hu).mpr hv.1, ?_⟩
      rw [hu]
      change D.Ψ v * D.Ψ X = D.Ψ X * D.Ψ v
      rw [← map_mul, ← map_mul, hv.2])
    (fun Y _ Z _ => by
      rw [← D.map_b]
      simp)

theorem centralizerIso_lin (X : A) (Y : A') : (D.centralizerIso X).lin Y = D.Ψ.symm Y := rfl

/-- `Ψ` maps `𝔤_X` onto `𝔤'_{Ψ X}`. -/
theorem mem_lieCentralizer_iff {X Y : A} :
    D.Ψ Y ∈ lieCentralizer 𝔤' (D.Ψ X) ↔ Y ∈ lieCentralizer 𝔤 X := by
  rw [mem_lieCentralizer, mem_lieCentralizer, D.mem_𝔤_iff, ← map_mul, ← map_mul,
    D.Ψ.injective.eq_iff]

/-- **Regular semisimplicity is preserved** by `Ψ`. -/
theorem isRegularSS_iff (X Y : A) :
    IsRegularSS (lieCentralizer 𝔤' (D.Ψ X)) (D.Ψ Y) ↔ IsRegularSS (lieCentralizer 𝔤 X) Y := by
  unfold IsRegularSS
  have hss : IsSS F (D.Ψ Y) ↔ IsSS F Y := ⟨fun h => by
    simpa using isSS_algHom D.Ψ.symm.toAlgHom h, isSS_algHom D.Ψ.toAlgHom⟩
  rw [hss, isLieAbelian_iff_forall_commute, isLieAbelian_iff_forall_commute]
  refine and_congr_right fun _ => ⟨fun h M₁ h₁ M₂ h₂ => ?_, fun h M₁ h₁ M₂ h₂ => ?_⟩
  · have := h (D.Ψ M₁) ?_ (D.Ψ M₂) ?_
    · rw [← map_mul, ← map_mul] at this
      exact D.Ψ.injective this
    all_goals
      rw [mem_lieCentralizer] at h₁ h₂ ⊢
      first
      | exact ⟨D.mem_lieCentralizer_iff.mpr h₁.1, by rw [← map_mul, ← map_mul, h₁.2]⟩
      | exact ⟨D.mem_lieCentralizer_iff.mpr h₂.1, by rw [← map_mul, ← map_mul, h₂.2]⟩
  · have h₁' : D.Ψ.symm M₁ ∈ lieCentralizer (lieCentralizer 𝔤 X) Y := by
      rw [mem_lieCentralizer] at h₁ ⊢
      refine ⟨D.mem_lieCentralizer_iff.mp (by rw [AlgEquiv.apply_symm_apply]; exact h₁.1), ?_⟩
      apply D.Ψ.injective
      simp only [map_mul, AlgEquiv.apply_symm_apply]
      exact h₁.2
    have h₂' : D.Ψ.symm M₂ ∈ lieCentralizer (lieCentralizer 𝔤 X) Y := by
      rw [mem_lieCentralizer] at h₂ ⊢
      refine ⟨D.mem_lieCentralizer_iff.mp (by rw [AlgEquiv.apply_symm_apply]; exact h₂.1), ?_⟩
      apply D.Ψ.injective
      simp only [map_mul, AlgEquiv.apply_symm_apply]
      exact h₂.2
    have := congrArg D.Ψ (h _ h₁' _ h₂')
    simp only [map_mul, AlgEquiv.apply_symm_apply] at this
    exact this

/-- Regular semisimplicity in `𝔤` and in `𝔤'` correspond. -/
theorem isRegularSS_iff' (Y : A) : IsRegularSS 𝔤' (D.Ψ Y) ↔ IsRegularSS 𝔤 Y := by
  have h := D.isRegularSS_iff 0 Y
  rwa [map_zero, lieCentralizer_zero, lieCentralizer_zero] at h

/-- `Ψ` is a homeomorphism (a linear map between spaces with the module topology). -/
theorem continuous_Ψ : Continuous D.Ψ := by
  have := IsModuleTopology.toContinuousAdd F A
  have := IsModuleTopology.toContinuousAdd F A'
  exact IsModuleTopology.continuous_of_linearMap D.Ψ.toLinearMap

theorem continuous_Ψ_symm : Continuous D.Ψ.symm := by
  have := IsModuleTopology.toContinuousAdd F A
  have := IsModuleTopology.toContinuousAdd F A'
  exact IsModuleTopology.continuous_of_linearMap D.Ψ.symm.toLinearMap

/-- `Ψ⁻¹ : 𝔤' → 𝔤`. -/
def toG (Z : ↥𝔤') : ↥𝔤 := ⟨D.Ψ.symm Z, (D.symm_mem_𝔤_iff _).mpr Z.2⟩

@[simp] theorem coe_toG (Z : ↥𝔤') : ((D.toG Z : ↥𝔤) : A) = D.Ψ.symm Z := rfl

section Expansion

variable (hconj' : ∀ g ∈ G', ∀ Y ∈ 𝔤', (g : A') * Y * (↑g⁻¹ : A') ∈ 𝔤')

/-- The bijection `Nil(𝔤'_{Ψ X}) ≃ Nil(𝔤_X)` induced by `Ψ⁻¹`. -/
def nilOrbitEquiv (X : A) :
    NilOrbit (lieGrpCentralizer G' (D.Ψ X)) (lieCentralizer 𝔤' (D.Ψ X)) ≃
      NilOrbit (lieGrpCentralizer G X) (lieCentralizer 𝔤 X) :=
  (nilOrbitCongr (grpCentralizer_one' (lieGrpCentralizer G' (D.Ψ X))).symm
      (lieCentralizer_units_one _).symm).trans
    (((D.centralizerIso X).nilOrbitEquiv
      (conj_mem_lieCentralizer_of_mem_lieGrpCentralizer hconj' (D.Ψ X))).trans
      (nilOrbitCongr (grpCentralizer_one' (lieGrpCentralizer G X))
        (lieCentralizer_units_one _)))

theorem nilOrbitEquiv_mem_nilReg_iff
    (hconj : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) (X : A) (O) :
    D.nilOrbitEquiv hconj' X O ∈ NilReg _ _ ↔ O ∈ NilReg _ _ :=
  (nilOrbitCongr_mem_nilReg_iff _ _ _).trans
    (((D.centralizerIso X).nilOrbitEquiv_mem_nilReg_iff
      (conj_mem_lieCentralizer_of_mem_lieGrpCentralizer hconj' (D.Ψ X))
      (conj_mem_lieCentralizer_of_mem_lieGrpCentralizer hconj X) _).trans
      (nilOrbitCongr_mem_nilReg_iff _ _ _))

/-- **`ĵ` along `Ψ`**: `ĵ(E O, Ψ⁻¹ Y) = ĵ(O, Y)` for `Y ∈ 𝔤'_{Ψ X}` regular semisimple, when `b` is
nondegenerate on `𝔤_X`, the regular set of `𝔤_X` is open and orbit measures on `𝔤_X` are unique
(`CentralizerIso.jHat_map`). -/
theorem jHat_nilOrbitEquiv (ψ : NontrivialAddChar F) {X : A}
    (hnd : (restrictForm (lieCentralizer 𝔤 X) b).Nondegenerate)
    (hopen : IsOpen {Z : ↥(lieCentralizer 𝔤 X) | IsRegularSS (lieCentralizer 𝔤 X) (Z : A)})
    (hu : ∀ O μ ν, IsOrbitMeasure (lieGrpCentralizer G X) (lieCentralizer 𝔤 X) b ψ O μ →
      IsOrbitMeasure (lieGrpCentralizer G X) (lieCentralizer 𝔤 X) b ψ O ν → μ = ν)
    (O) {Y : A'} (hY : Y ∈ lieCentralizer 𝔤' (D.Ψ X))
    (hYr : IsRegularSS (lieCentralizer 𝔤' (D.Ψ X)) Y) :
    jHat (lieGrpCentralizer G X) (lieCentralizer 𝔤 X) b ψ (D.nilOrbitEquiv hconj' X O)
        (D.Ψ.symm Y) =
      jHat (lieGrpCentralizer G' (D.Ψ X)) (lieCentralizer 𝔤' (D.Ψ X)) b' ψ O Y := by
  have e𝔤₀ : lieCentralizer (lieCentralizer 𝔤' (D.Ψ X)) ((1 : A'ˣ) : A') =
      lieCentralizer 𝔤' (D.Ψ X) := lieCentralizer_units_one _
  have e𝔤₁ : lieCentralizer (lieCentralizer 𝔤 X) ((1 : Aˣ) : A) = lieCentralizer 𝔤 X :=
    lieCentralizer_units_one _
  have eG₀ := grpCentralizer_one' (lieGrpCentralizer G' (D.Ψ X))
  have eG₁ := grpCentralizer_one' (lieGrpCentralizer G X)
  have hnd' : (restrictForm (lieCentralizer (lieCentralizer 𝔤 X) ((1 : Aˣ) : A)) b).Nondegenerate
    := by rw [e𝔤₁]; exact hnd
  have hopen' : IsOpen {Z : ↥(lieCentralizer (lieCentralizer 𝔤 X) ((1 : Aˣ) : A)) |
      IsRegularSS (lieCentralizer (lieCentralizer 𝔤 X) ((1 : Aˣ) : A)) (Z : A)} := by
    rw [e𝔤₁]; exact hopen
  have hu' : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer (lieGrpCentralizer G X) 1)
      (lieCentralizer (lieCentralizer 𝔤 X) ((1 : Aˣ) : A)) b ψ O' μ →
      IsOrbitMeasure (grpCentralizer (lieGrpCentralizer G X) 1)
      (lieCentralizer (lieCentralizer 𝔤 X) ((1 : Aˣ) : A)) b ψ O' ν → μ = ν := by
    rw [eG₁, e𝔤₁]
    exact hu
  have hY' : Y ∈ lieCentralizer (lieCentralizer 𝔤' (D.Ψ X)) ((1 : A'ˣ) : A') :=
    mem_lieCentralizer_units_one'.mpr hY
  have hYr' : IsRegularSS (lieCentralizer (lieCentralizer 𝔤' (D.Ψ X)) ((1 : A'ˣ) : A')) Y := by
    rw [e𝔤₀]; exact hYr
  unfold nilOrbitEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply, jHat_nilOrbitCongr eG₁ _,
    ← jHat_nilOrbitCongr eG₀.symm e𝔤₀.symm _ ψ O Y,
    ← D.centralizerIso_lin X Y]
  exact (D.centralizerIso X).jHat_map
    (conj_mem_lieCentralizer_of_mem_lieGrpCentralizer hconj' (D.Ψ X)) ψ hnd' hopen' hu' _ Y hY'
    hYr'

/-- **A local expansion of `θ` at `X` gives one of `θ ∘ Ψ⁻¹` at `Ψ X`**, with the coefficients
transported by `nilOrbitEquiv`, when `b` is nondegenerate on `𝔤_X`, the regular set of `𝔤_X` is
open and orbit measures on `𝔤_X` are unique. -/
theorem hasGermExpansionLie (ψ : NontrivialAddChar F) {θ : ↥𝔤 → ℂ} {X : A}
    (hnd : (restrictForm (lieCentralizer 𝔤 X) b).Nondegenerate)
    (hopen : IsOpen {Z : ↥(lieCentralizer 𝔤 X) | IsRegularSS (lieCentralizer 𝔤 X) (Z : A)})
    (hu : ∀ O μ ν, IsOrbitMeasure (lieGrpCentralizer G X) (lieCentralizer 𝔤 X) b ψ O μ →
      IsOrbitMeasure (lieGrpCentralizer G X) (lieCentralizer 𝔤 X) b ψ O ν → μ = ν)
    {c : NilOrbit (lieGrpCentralizer G X) (lieCentralizer 𝔤 X) → ℂ}
    (hc : HasGermExpansionLie G 𝔤 b ψ θ X c) :
    HasGermExpansionLie G' 𝔤' b' ψ (fun Z => θ (D.toG Z)) (D.Ψ X)
      (fun O => c (D.nilOrbitEquiv hconj' X O)) := by
  obtain ⟨hfin, ω, hω, hexp⟩ := hc
  refine ⟨?_, (fun Y => D.Ψ.symm Y) ⁻¹' ω, D.continuous_Ψ_symm.continuousAt.preimage_mem_nhds
    (by simpa using hω), fun Y hYω hY hYr Z hZ => ?_⟩
  · change (Function.support (c ∘ D.nilOrbitEquiv hconj' X)).Finite
    rw [Function.support_comp_eq_preimage]
    exact hfin.preimage (D.nilOrbitEquiv hconj' X).injective.injOn
  have hYm : D.Ψ.symm Y ∈ lieCentralizer 𝔤 X :=
    D.mem_lieCentralizer_iff.mp (by rwa [AlgEquiv.apply_symm_apply])
  have hYr' : IsRegularSS (lieCentralizer 𝔤 X) (D.Ψ.symm Y) :=
    (D.isRegularSS_iff X _).mp (by rwa [AlgEquiv.apply_symm_apply])
  have hZ' : ((D.toG Z : ↥𝔤) : A) = X + D.Ψ.symm Y := by
    rw [coe_toG, hZ, map_add, AlgEquiv.symm_apply_apply]
  change θ (D.toG Z) = _
  rw [hexp _ hYω hYm hYr' _ hZ', ← finsum_comp_equiv (D.nilOrbitEquiv hconj' X)]
  refine finsum_congr fun O => ?_
  rw [D.jHat_nilOrbitEquiv hconj' ψ hnd hopen hu O hY hYr]

include hconj' in
/-- **Quasi-characters correspond**: if `θ` is a quasi-character on `(G, 𝔤, b)` and, at every
semisimple `X ∈ 𝔤`, `b` is nondegenerate on `𝔤_X`, the regular set of `𝔤_X` is open and orbit
measures on `𝔤_X` are unique, then `θ ∘ Ψ⁻¹` is a quasi-character on `(G', 𝔤', b')`. -/
theorem isLieQuasiCharacter (ψ : NontrivialAddChar F) {θ : ↥𝔤 → ℂ}
    (hfacts : ∀ X ∈ 𝔤, IsSS F X →
      (restrictForm (lieCentralizer 𝔤 X) b).Nondegenerate ∧
      IsOpen {Z : ↥(lieCentralizer 𝔤 X) | IsRegularSS (lieCentralizer 𝔤 X) (Z : A)} ∧
      ∀ O μ ν, IsOrbitMeasure (lieGrpCentralizer G X) (lieCentralizer 𝔤 X) b ψ O μ →
        IsOrbitMeasure (lieGrpCentralizer G X) (lieCentralizer 𝔤 X) b ψ O ν → μ = ν)
    (hθ : IsLieQuasiCharacter G 𝔤 b ψ θ) :
    IsLieQuasiCharacter G' 𝔤' b' ψ (fun Z => θ (D.toG Z)) := by
  obtain ⟨hinv, hloc⟩ := hθ
  refine ⟨fun g hg Y Z hY hZ => ?_, fun X' hX' => ?_⟩
  · set u : Aˣ := Units.map D.Ψ.symm.toAlgHom.toMonoidHom g
    have hu : ((g : A'ˣ) : A') = D.Ψ (u : A) := by
      change (g : A') = D.Ψ (D.Ψ.symm g)
      rw [AlgEquiv.apply_symm_apply]
    have huG : u ∈ G := (D.mem_G_iff u g hu).mp hg
    have hYreg : ((D.toG Y : ↥𝔤) : A) ∈ regularSetLie 𝔤 := by
      refine ⟨(D.toG Y).2, (D.isRegularSS_iff' _).mp ?_⟩
      rw [coe_toG, AlgEquiv.apply_symm_apply]
      exact hY.2
    refine hinv u huG _ _ hYreg ?_
    rw [coe_toG, coe_toG, hZ, map_mul, map_mul]
    rfl
  · have hX : D.Ψ.symm X' ∈ 𝔤 := (D.symm_mem_𝔤_iff _).mpr X'.2
    have hss : IsSS F (D.Ψ.symm (X' : A')) := isSS_algHom D.Ψ.symm.toAlgHom hX'
    obtain ⟨hnd, hopen, hu⟩ := hfacts _ hX hss
    obtain ⟨c, hc⟩ := hloc ⟨_, hX⟩ hss
    have h := D.hasGermExpansionLie hconj' ψ hnd hopen hu hc
    have key : ∀ Y : A', Y = (X' : A') →
        (∃ c, HasGermExpansionLie G' 𝔤' b' ψ (fun Z => θ (D.toG Z)) Y c) →
        ∃ c, HasGermExpansionLie G' 𝔤' b' ψ (fun Z => θ (D.toG Z)) (X' : A') c := by
      rintro Y rfl h
      exact h
    exact key _ (D.Ψ.apply_symm_apply _) ⟨_, h⟩

end Expansion

/-- **Openness of the regular set of `𝔤_X` corresponds**: the regular set of `𝔤'_{Ψ X}` is the
image of that of `𝔤_X` under the homeomorphism `Ψ`. -/
theorem isOpen_setOf_isRegularSS (X : A)
    (hopen : IsOpen {Z : ↥(lieCentralizer 𝔤 X) | IsRegularSS (lieCentralizer 𝔤 X) (Z : A)}) :
    IsOpen {Z : ↥(lieCentralizer 𝔤' (D.Ψ X)) |
      IsRegularSS (lieCentralizer 𝔤' (D.Ψ X)) (Z : A')} := by
  let f : ↥(lieCentralizer 𝔤' (D.Ψ X)) → ↥(lieCentralizer 𝔤 X) := fun Z =>
    ⟨D.Ψ.symm Z, D.mem_lieCentralizer_iff.mp (by rw [AlgEquiv.apply_symm_apply]; exact Z.2)⟩
  have hf : Continuous f := (D.continuous_Ψ_symm.comp continuous_subtypeVal).subtype_mk _
  convert hopen.preimage hf using 1
  ext Z
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, f]
  rw [← D.isRegularSS_iff X, AlgEquiv.apply_symm_apply]

/-! ### The induced isomorphisms `𝔤 ≃ 𝔤'`, `G ≃ G'` and the self-dual measures -/

/-- `Ψ : 𝔤 → 𝔤'`, a linear equivalence (inverse `toG`). -/
def lieEquiv : ↥𝔤 ≃ₗ[F] ↥𝔤' where
  toFun Y := ⟨D.Ψ Y, (D.mem_𝔤_iff _).mpr Y.2⟩
  invFun Y := D.toG Y
  map_add' _ _ := Subtype.ext (map_add D.Ψ _ _)
  map_smul' _ _ := Subtype.ext (map_smul D.Ψ _ _)
  left_inv _ := Subtype.ext (D.Ψ.symm_apply_apply _)
  right_inv _ := Subtype.ext (D.Ψ.apply_symm_apply _)

@[simp] theorem coe_lieEquiv (Y : ↥𝔤) : ((D.lieEquiv Y : ↥𝔤') : A') = D.Ψ Y := rfl

@[simp] theorem lieEquiv_symm_apply (Y : ↥𝔤') : D.lieEquiv.symm Y = D.toG Y := rfl

theorem continuous_lieEquiv : Continuous D.lieEquiv :=
  (D.continuous_Ψ.comp continuous_subtypeVal).subtype_mk _

theorem continuous_toG : Continuous D.toG :=
  (D.continuous_Ψ_symm.comp continuous_subtypeVal).subtype_mk _

/-- `Ψ : 𝔤 → 𝔤'` as a homeomorphism. -/
def lieHomeomorph : ↥𝔤 ≃ₜ ↥𝔤' where
  toEquiv := D.lieEquiv.toEquiv
  continuous_toFun := D.continuous_lieEquiv
  continuous_invFun := D.continuous_toG

@[simp] theorem lieHomeomorph_apply (Y : ↥𝔤) : D.lieHomeomorph Y = D.lieEquiv Y := rfl

/-- **The self-dual measures correspond**: `dY' = Ψ_* dY` (`selfDualMeasure_map`; `Ψ` carries `b`
to `b'`). -/
theorem selfDualHaar_map (ψ : NontrivialAddChar F) :
    selfDualHaar 𝔤' b' ψ = (selfDualHaar 𝔤 b ψ).map D.lieEquiv := by
  have := isModuleTopology_lieSubalgebra 𝔤
  have := isModuleTopology_lieSubalgebra 𝔤'
  have := isTopologicalAddGroup_lieSubalgebra 𝔤
  have := isTopologicalAddGroup_lieSubalgebra 𝔤'
  exact selfDualMeasure_map D.lieEquiv D.continuous_lieEquiv D.continuous_toG
    (fun u v => D.map_b u v) ψ

/-- `Ψ : G → G'` as an isomorphism of topological groups. -/
def grpEquiv : ↥G ≃ₜ* ↥G' where
  toFun g := ⟨Units.map D.Ψ.toAlgHom.toMonoidHom g, (D.mem_G_iff g _ rfl).mpr g.2⟩
  invFun g := ⟨Units.map D.Ψ.symm.toAlgHom.toMonoidHom g, (D.mem_G_iff _ g (by
    change ((g : A'ˣ) : A') = D.Ψ (D.Ψ.symm g)
    rw [AlgEquiv.apply_symm_apply])).mp g.2⟩
  left_inv g := Subtype.ext (Units.ext (D.Ψ.symm_apply_apply _))
  right_inv g := Subtype.ext (Units.ext (D.Ψ.apply_symm_apply _))
  map_mul' g h := Subtype.ext (Units.ext (map_mul D.Ψ _ _))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Units.continuous_iff.2 ⟨D.continuous_Ψ.comp (Units.continuous_val.comp
      continuous_subtypeVal), D.continuous_Ψ.comp (Units.continuous_coe_inv.comp
      continuous_subtypeVal)⟩
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact Units.continuous_iff.2 ⟨D.continuous_Ψ_symm.comp (Units.continuous_val.comp
      continuous_subtypeVal), D.continuous_Ψ_symm.comp (Units.continuous_coe_inv.comp
      continuous_subtypeVal)⟩

@[simp] theorem coe_grpEquiv (g : ↥G) :
    (((D.grpEquiv g : ↥G') : A'ˣ) : A') = D.Ψ ((g : Aˣ) : A) := rfl

@[simp] theorem coe_grpEquiv_inv (g : ↥G) :
    ((((D.grpEquiv g)⁻¹ : ↥G') : A'ˣ) : A') = D.Ψ (((g⁻¹ : ↥G) : Aˣ) : A) := rfl

end AlgEquivData

end GSpinGGP
