/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.FixLieCentralizer
import GSpinGGP.TraceFormula.JHatScale

/-!
# `ĵ` under change of group and along algebra embeddings

Two elementary invariances of the functions `ĵ(O, ·)` (Beuzart-Plessis, Astérisque 418, §1.8;
Thesis §4.1.1), all consequences of the uniqueness of the objects defining them.

* `nilOrbitCongrOfConj`, `jHat_nilOrbitCongrOfConj`: a group enters `Nil(𝔪)`, the orbit measures and
  `ĵ` only through the transformations it induces on `𝔪`;
* `CentralizerIso.ofAlgHom`, `nilOrbitMapEquiv`, `jHat_nilOrbitMapEquiv`: for an injective algebra
  map `Φ : A → A'`, `ĵ_{Φ(𝔫), b'}(Φ O, Φ X) = ĵ_{𝔫, b' ∘ Φ}(O, X)`.
-/

noncomputable section

open Topology MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## Groups acting through the same transformations -/

section ConjCongr

variable {F : Type*} [NontriviallyNormedField F] {A : Type*} [Ring A] [Algebra F A]
  {G₁ G₂ : Subgroup Aˣ} {𝔪 : LieSubalgebra F A}

/-- `Nil(𝔪)` is the same for two groups inducing the same transformations of `𝔪`. -/
def nilOrbitCongrOfConj
    (h₁₂ : ∀ g ∈ G₁, ∃ k ∈ G₂, ∀ Y ∈ 𝔪, (g : A) * Y * (↑g⁻¹ : A) = (k : A) * Y * (↑k⁻¹ : A))
    (h₂₁ : ∀ g ∈ G₂, ∃ k ∈ G₁, ∀ Y ∈ 𝔪, (g : A) * Y * (↑g⁻¹ : A) = (k : A) * Y * (↑k⁻¹ : A)) :
    NilOrbit G₁ 𝔪 ≃ NilOrbit G₂ 𝔪 :=
  Quotient.congr (Equiv.refl _) fun X Y =>
    ⟨fun ⟨g, hg, h⟩ => by
      obtain ⟨k, hk, hgk⟩ := h₁₂ g hg
      exact ⟨k, hk, (hgk _ X.property.1).symm.trans h⟩, fun ⟨g, hg, h⟩ => by
      obtain ⟨k, hk, hgk⟩ := h₂₁ g hg
      exact ⟨k, hk, (hgk _ X.property.1).symm.trans h⟩⟩

variable
    (h₁₂ : ∀ g ∈ G₁, ∃ k ∈ G₂, ∀ Y ∈ 𝔪, (g : A) * Y * (↑g⁻¹ : A) = (k : A) * Y * (↑k⁻¹ : A))
    (h₂₁ : ∀ g ∈ G₂, ∃ k ∈ G₁, ∀ Y ∈ 𝔪, (g : A) * Y * (↑g⁻¹ : A) = (k : A) * Y * (↑k⁻¹ : A))

theorem nilOrbitCongrOfConj_mk (X : {X : A // X ∈ 𝔪 ∧ IsNilpotent X}) :
    nilOrbitCongrOfConj h₁₂ h₂₁ (Quotient.mk _ X) = Quotient.mk _ X := rfl

theorem nilOrbitSet_nilOrbitCongrOfConj (O : NilOrbit G₁ 𝔪) :
    nilOrbitSet (nilOrbitCongrOfConj h₁₂ h₂₁ O) = nilOrbitSet O := by
  ext X
  exact exists_congr fun _ => (nilOrbitCongrOfConj h₁₂ h₂₁).apply_eq_iff_eq (x := Quotient.mk _ _)

theorem nilOrbitCongrOfConj_mem_nilReg_iff
    (hG : ∀ g ∈ G₁, ∀ Y ∈ 𝔪, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔪) (O : NilOrbit G₁ 𝔪) :
    nilOrbitCongrOfConj h₁₂ h₂₁ O ∈ NilReg G₂ 𝔪 ↔ O ∈ NilReg G₁ 𝔪 := by
  induction O using Quotient.inductionOn with | h X => ?_
  have hG' : ∀ g ∈ G₂, ∀ Y ∈ 𝔪, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔪 := fun g hg Y hY => by
    obtain ⟨k, hk, hgk⟩ := h₂₁ g hg
    rw [hgk Y hY]; exact hG k hk Y hY
  rw [nilOrbitCongrOfConj_mk]
  exact (mk_mem_nilReg_iff hG' X).trans (mk_mem_nilReg_iff hG X).symm

variable [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A] [PAdicField F]
  (b : LinearMap.BilinForm F A) (ψ : NontrivialAddChar F)

/-- Orbit measures are the same for `G₁` and `G₂`: a group enters only through its transformations
of `𝔪`. -/
theorem isOrbitMeasure_nilOrbitCongrOfConj (O : NilOrbit G₁ 𝔪) :
    IsOrbitMeasure G₂ 𝔪 b ψ (nilOrbitCongrOfConj h₁₂ h₂₁ O) = IsOrbitMeasure G₁ 𝔪 b ψ O := by
  funext μ
  have key : ∀ {g k : Aˣ}, (∀ Y ∈ 𝔪, (g : A) * Y * (↑g⁻¹ : A) = (k : A) * Y * (↑k⁻¹ : A)) →
      ∀ S : Set ↥𝔪, (Subtype.val ⁻¹' (conjAd F g ⁻¹' (Subtype.val '' S)) : Set ↥𝔪) =
        Subtype.val ⁻¹' (conjAd F k ⁻¹' (Subtype.val '' S)) := fun h S => by
    ext Y
    simp only [Set.mem_preimage, conjAd_apply, h Y Y.property]
  unfold IsOrbitMeasure
  rw [nilOrbitSet_nilOrbitCongrOfConj]
  refine propext (and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun h g hg S hS => ?_, fun h g hg S hS => ?_⟩)
  · obtain ⟨k, hk, hgk⟩ := h₁₂ g hg
    rw [key hgk]; exact h k hk S hS
  · obtain ⟨k, hk, hgk⟩ := h₂₁ g hg
    rw [key hgk]; exact h k hk S hS

theorem isJHat_nilOrbitCongrOfConj (O : NilOrbit G₁ 𝔪) :
    IsJHat G₂ 𝔪 b ψ (nilOrbitCongrOfConj h₁₂ h₂₁ O) = IsJHat G₁ 𝔪 b ψ O := by
  unfold IsJHat orbitMeasure
  rw [isOrbitMeasure_nilOrbitCongrOfConj]

/-- **`ĵ` depends on the group only through its transformations of `𝔪`.** -/
theorem jHat_nilOrbitCongrOfConj (O : NilOrbit G₁ 𝔪) (X : A) :
    jHat G₂ 𝔪 b ψ (nilOrbitCongrOfConj h₁₂ h₂₁ O) X = jHat G₁ 𝔪 b ψ O X := by
  unfold jHat
  rw [isJHat_nilOrbitCongrOfConj]

end ConjCongr

/-! ## Transport along an injective algebra map -/

section AlgHom

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
  {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
  {A' : Type*} [Ring A'] [Algebra F A'] [TopologicalSpace A'] [Module.Finite F A']
  [IsModuleTopology F A']

/-- **An injective algebra map `Φ` as an isomorphism of descent data**, from `(H, 𝔫)` with the
pulled-back form to `(Φ(H), Φ(𝔫))`. -/
def CentralizerIso.ofAlgHom (Φ : A →ₐ[F] A') (hΦ : Function.Injective Φ) (H : Subgroup Aˣ)
    (𝔫 : LieSubalgebra F A) (b : LinearMap.BilinForm F A) (b' : LinearMap.BilinForm F A')
    (hb : ∀ X Y, b' (Φ X) (Φ Y) = b X Y) :
    CentralizerIso H 𝔫 b (H.map (Units.map Φ.toMonoidHom)) (𝔫.map Φ.toLieHom) b' 1 1 where
  lin := Φ.toLinearMap
  bijOn := by
    rw [Units.val_one, Units.val_one, lieCentralizer_one, lieCentralizer_one]
    refine ⟨fun Y hY => (LieSubalgebra.mem_map _ _ _).mpr ⟨Y, hY, rfl⟩, hΦ.injOn, fun X hX => ?_⟩
    obtain ⟨Y, hY, e⟩ := (LieSubalgebra.mem_map _ _ _).mp hX
    exact ⟨Y, hY, e⟩
  map_commutator := fun X _ Y _ => by
    change Φ _ = Φ X * Φ Y - Φ Y * Φ X
    rw [map_sub, map_mul, map_mul]
  map_bilin := fun X _ Y _ => hb X Y
  isNilpotent_iff := fun X _ => IsNilpotent.map_iff (f := Φ) hΦ
  isRegularSS_iff := fun X _ => by
    rw [Units.val_one, Units.val_one, lieCentralizer_one, lieCentralizer_one]
    exact isRegularSS_map_iff Φ hΦ 𝔫 X
  map_orbitMap := by
    obtain ⟨U, hU, h⟩ := exists_nhds_map_orbitMap Φ
    exact ⟨U, hU, fun X _ Y _ hY => h X Y hY⟩
  grp := Units.map Φ.toMonoidHom
  grp_mapsTo := fun g hg => by
    rw [grpCentralizer_one] at hg ⊢
    exact Subgroup.mem_map_of_mem _ hg
  grp_surjOn := fun g hg => by
    rw [grpCentralizer_one] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    exact ⟨h, by rw [grpCentralizer_one]; exact hh, rfl⟩
  map_conj := fun g _ X _ => by
    change Φ _ = _
    rw [map_mul, map_mul]
    rfl

end AlgHom

/-! ## Nilpotent orbits and `ĵ` along an injective algebra map -/

section Orbits

variable {F : Type*} [NontriviallyNormedField F] {A : Type*} [Ring A] [Algebra F A]
  {A' : Type*} [Ring A'] [Algebra F A']
  (Φ : A →ₐ[F] A') (hΦ : Function.Injective Φ) (H : Subgroup Aˣ) (𝔫 : LieSubalgebra F A)

/-- `Nil(𝔫) ≃ Nil(Φ(𝔫))` for `H` and `Φ(H)`, `X ↦ Φ X`. -/
def nilOrbitMapEquiv : NilOrbit H 𝔫 ≃
    NilOrbit (H.map (Units.map Φ.toMonoidHom)) (𝔫.map Φ.toLieHom) :=
  Quotient.congr
    (Equiv.ofBijective (fun X : {X : A // X ∈ 𝔫 ∧ IsNilpotent X} =>
      (⟨Φ X.1, (LieSubalgebra.mem_map _ _ _).mpr ⟨X.1, X.2.1, rfl⟩, X.2.2.map Φ⟩ :
        {X : A' // X ∈ 𝔫.map Φ.toLieHom ∧ IsNilpotent X}))
      ⟨fun _ _ h => Subtype.ext (hΦ (congrArg Subtype.val h)), fun ⟨Y, hY, hYn⟩ => by
        obtain ⟨X, hX, rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hY
        exact ⟨⟨X, hX, (IsNilpotent.map_iff (f := Φ) hΦ).mp hYn⟩, rfl⟩⟩)
    fun X Y => by
      have e : ∀ g : Aˣ, Φ ((g : A) * X.1 * (↑g⁻¹ : A)) =
          (Units.map Φ.toMonoidHom g : A') * Φ X.1 * (↑(Units.map Φ.toMonoidHom g)⁻¹ : A') :=
        fun g => by rw [map_mul, map_mul]; rfl
      constructor
      · rintro ⟨g, hg, h⟩
        exact ⟨_, Subgroup.mem_map_of_mem _ hg, (e g).symm.trans (congrArg Φ h)⟩
      · rintro ⟨_, ⟨g, hg, rfl⟩, h⟩
        exact ⟨g, hg, hΦ ((e g).trans h)⟩

theorem nilOrbitMapEquiv_mk (X : {X : A // X ∈ 𝔫 ∧ IsNilpotent X}) :
    nilOrbitMapEquiv Φ hΦ H 𝔫 (Quotient.mk _ X) =
      Quotient.mk _ ⟨Φ X.1, (LieSubalgebra.mem_map _ _ _).mpr ⟨X.1, X.2.1, rfl⟩, X.2.2.map Φ⟩ :=
  rfl

end Orbits

/-- `Φ(H)` preserves `Φ(𝔫)`. -/
theorem conj_mem_map_algHom {K : Type*} [Field K] {A A' : Type*} [Ring A] [Algebra K A] [Ring A']
    [Algebra K A'] (Φ : A →ₐ[K] A') (H : Subgroup Aˣ) (𝔫 : LieSubalgebra K A)
    (hH : ∀ g ∈ H, ∀ Y ∈ 𝔫, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔫) :
    ∀ g ∈ H.map (Units.map Φ.toMonoidHom), ∀ Y ∈ 𝔫.map Φ.toLieHom,
      (g : A') * Y * (↑g⁻¹ : A') ∈ 𝔫.map Φ.toLieHom := by
  rintro _ ⟨h, hh, rfl⟩ _ hY
  obtain ⟨Y, hY', rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hY
  refine (LieSubalgebra.mem_map _ _ _).mpr ⟨_, hH h hh Y hY', ?_⟩
  change Φ _ = _
  rw [map_mul, map_mul]
  rfl

section AlgHomOrbits

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
  {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
  {A' : Type*} [Ring A'] [Algebra F A'] [TopologicalSpace A'] [Module.Finite F A']
  [IsModuleTopology F A']
  (Φ : A →ₐ[F] A') (hΦ : Function.Injective Φ) (H : Subgroup Aˣ) (𝔫 : LieSubalgebra F A)
  (hH : ∀ g ∈ H, ∀ Y ∈ 𝔫, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔫)

/-- `nilOrbitMapEquiv` is the bijection of nilpotent orbits of `CentralizerIso.ofAlgHom`. -/
theorem nilOrbitMapEquiv_eq {b : LinearMap.BilinForm F A} {b' : LinearMap.BilinForm F A'}
    (hb : ∀ X Y, b' (Φ X) (Φ Y) = b X Y) (O : NilOrbit H 𝔫) :
    nilOrbitMapEquiv Φ hΦ H 𝔫 O =
      nilOrbitCongr (grpCentralizer_one _) (lieCentralizer_one _)
        ((CentralizerIso.ofAlgHom Φ hΦ H 𝔫 b b' hb).nilOrbitEquiv hH
          (nilOrbitCongr (grpCentralizer_one _).symm (lieCentralizer_one _).symm O)) := by
  induction O using Quotient.inductionOn with | h X => ?_
  symm
  change nilOrbitCongr _ _ ((CentralizerIso.ofAlgHom Φ hΦ H 𝔫 b b' hb).nilOrbitMap
    (nilOrbitCongr _ _ (Quotient.mk _ X))) = _
  rw [nilOrbitCongr_mk]
  exact nilOrbitCongr_mk _ _ _

include hH in
theorem nilOrbitMapEquiv_mem_nilReg_iff (O : NilOrbit H 𝔫) :
    nilOrbitMapEquiv Φ hΦ H 𝔫 O ∈ NilReg _ _ ↔ O ∈ NilReg _ _ := by
  rw [nilOrbitMapEquiv_eq Φ hΦ H 𝔫 hH (b := 0) (b' := 0) fun _ _ => rfl]
  exact (nilOrbitCongr_mem_nilReg_iff _ _ _).trans
    (((CentralizerIso.ofAlgHom Φ hΦ H 𝔫 0 0 fun _ _ => rfl).nilOrbitEquiv_mem_nilReg_iff hH
      (conj_mem_map_algHom Φ H 𝔫 hH) _).trans (nilOrbitCongr_mem_nilReg_iff _ _ _))

include hH in
/-- **`ĵ_{Φ(𝔫), b'}(Φ O, Φ X) = ĵ_{𝔫, b' ∘ Φ}(O, X)`** for `X ∈ 𝔫` regular semisimple
(`CentralizerIso.jHat_map_of_eq_left`), when `b'` is nondegenerate on `Φ(𝔫)`, the regular semisimple
set of `𝔫` is open and orbit measures on `𝔫` are unique. -/
theorem jHat_nilOrbitMapEquiv {b : LinearMap.BilinForm F A} {b' : LinearMap.BilinForm F A'}
    (hb : ∀ X Y, b' (Φ X) (Φ Y) = b X Y) (ψ : NontrivialAddChar F)
    (hnd : (restrictForm (𝔫.map Φ.toLieHom) b').Nondegenerate)
    (hopen : IsOpen {Z : ↥𝔫 | IsRegularSS 𝔫 (Z : A)})
    (hu : ∀ O μ ν, IsOrbitMeasure H 𝔫 b ψ O μ → IsOrbitMeasure H 𝔫 b ψ O ν → μ = ν)
    (O : NilOrbit H 𝔫) {X : A} (hX : X ∈ 𝔫) (hXr : IsRegularSS 𝔫 X) :
    jHat (H.map (Units.map Φ.toMonoidHom)) (𝔫.map Φ.toLieHom) b' ψ
        (nilOrbitMapEquiv Φ hΦ H 𝔫 O) (Φ X) = jHat H 𝔫 b ψ O X := by
  rw [nilOrbitMapEquiv_eq Φ hΦ H 𝔫 hH hb]
  exact (CentralizerIso.ofAlgHom Φ hΦ H 𝔫 b b' hb).jHat_map_of_eq_left hH ψ
    (grpCentralizer_one _).symm (lieCentralizer_one _).symm (grpCentralizer_one _)
    (lieCentralizer_one _) hnd hopen hu O hX hXr

end AlgHomOrbits

end GSpinGGP
