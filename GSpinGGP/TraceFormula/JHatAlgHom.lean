/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CentralizerIsoProd
import GSpinGGP.TraceFormula.FixLieCentralizer
import GSpinGGP.TraceFormula.JHatCentral

/-!
# `ĵ` under change of group and along algebra embeddings

Two elementary invariances of the functions `ĵ(O, ·)` (Beuzart-Plessis, Astérisque 418, §1.8;
Thesis §4.1.1), all consequences of the uniqueness of the objects defining them.

* `nilOrbitCongrOfConj`, `jHat_nilOrbitCongrOfConj`: a group enters `Nil(𝔪)`, the orbit measures and
  `ĵ` only through the transformations it induces on `𝔪`;
* `CentralizerIso.ofAlgHom`, `nilOrbitMapEquiv`, `jHat_nilOrbitMapEquiv`: for an injective algebra
  map `Φ : A → A'`, `ĵ_{Φ(𝔫), b'}(Φ O, Φ X) = ĵ_{𝔫, b' ∘ Φ}(O, X)` (specialized from
  `CentralizerIso.ofNonUnital`);
* `nilOrbitEmbed`, `nilOrbitEmbed_mem_nilReg_iff`, `jHat_nilOrbitEmbed`,
  `exists_isOrbitMeasure_isJHat_nilOrbitEmbed_iff`: the same transport for any injective non-unital
  algebra map `e : A →ₙₐ[F] A'` and any group `G ≤ A'ˣ` inducing the same conjugation action on
  `e(𝔫)` as `H`.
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
pulled-back form to `(Φ(H), Φ(𝔫))` (the unital specialization of `CentralizerIso.ofNonUnital`). -/
def CentralizerIso.ofAlgHom (Φ : A →ₐ[F] A') (hΦ : Function.Injective Φ) (H : Subgroup Aˣ)
    (𝔫 : LieSubalgebra F A) (b : LinearMap.BilinForm F A) (b' : LinearMap.BilinForm F A')
    (hb : ∀ X Y, b' (Φ X) (Φ Y) = b X Y) :
    CentralizerIso H 𝔫 b (H.map (Units.map Φ.toMonoidHom)) (𝔫.map Φ.toLieHom) b' 1 1 :=
  let h := CentralizerIso.ofNonUnital (Φ : A →ₙₐ[F] A') hΦ H (fun _ => LieSubalgebra.mem_map _ _ _)
    (fun X _ Y _ => hb X Y)
  { lin := Φ.toLinearMap
    bijOn := h.bijOn
    map_commutator := h.map_commutator
    map_bilin := h.map_bilin
    isNilpotent_iff := h.isNilpotent_iff
    isRegularSS_iff := h.isRegularSS_iff
    map_orbitMap := h.map_orbitMap
    grp := Units.map Φ.toMonoidHom
    grp_mapsTo := by rw [← unitsExt_algHom Φ]; exact h.grp_mapsTo
    grp_surjOn := by rw [← unitsExt_algHom Φ]; exact h.grp_surjOn
    map_conj := by simp only [← unitsExt_algHom Φ]; exact h.map_conj }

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

/-! ## Nilpotent orbits and `ĵ` along an injective non-unital algebra map -/

section NonUnitalOrbits

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
  {A' : Type*} [Ring A'] [Algebra F A'] [TopologicalSpace A'] [Module.Finite F A']
  [IsModuleTopology F A']
  (e : A →ₙₐ[F] A') (he : Function.Injective e) {H : Subgroup Aˣ} {G : Subgroup A'ˣ}
  {𝔫 : LieSubalgebra F A} {𝔪 : LieSubalgebra F A'} (h𝔪 : ∀ Z, Z ∈ 𝔪 ↔ ∃ X ∈ 𝔫, e X = Z)
  (hH : ∀ g ∈ H, ∀ Y ∈ 𝔫, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔫)
  (hHG : ∀ h ∈ H, ∃ g ∈ G, ∀ X ∈ 𝔫,
    e ((h : A) * X * (↑h⁻¹ : A)) = (g : A') * e X * (↑g⁻¹ : A'))
  (hGH : ∀ g ∈ G, ∃ h ∈ H, ∀ X ∈ 𝔫,
    e ((h : A) * X * (↑h⁻¹ : A)) = (g : A') * e X * (↑g⁻¹ : A'))

set_option linter.unusedSectionVars false in
include h𝔪 hHG in
theorem embed_conj₁₂ : ∀ g ∈ H.map (unitsExt e), ∃ k ∈ G, ∀ Y ∈ 𝔪,
    (g : A') * Y * (↑g⁻¹ : A') = (k : A') * Y * (↑k⁻¹ : A') := by
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨g, hg, hgh⟩ := hHG h hh
  refine ⟨g, hg, fun Y hY => ?_⟩
  obtain ⟨X, hX, rfl⟩ := (h𝔪 Y).mp hY
  rw [← hgh X hX, unitsExt_conj]

set_option linter.unusedSectionVars false in
include h𝔪 hGH in
theorem embed_conj₂₁ : ∀ g ∈ G, ∃ k ∈ H.map (unitsExt e), ∀ Y ∈ 𝔪,
    (g : A') * Y * (↑g⁻¹ : A') = (k : A') * Y * (↑k⁻¹ : A') := by
  intro g hg
  obtain ⟨h, hh, hgh⟩ := hGH g hg
  refine ⟨_, Subgroup.mem_map_of_mem _ hh, fun Y hY => ?_⟩
  obtain ⟨X, hX, rfl⟩ := (h𝔪 Y).mp hY
  rw [← hgh X hX, unitsExt_conj]

/-- **`Nil(H, 𝔫) ≃ Nil(G, e 𝔫)`** along an injective non-unital algebra map `e` when `H` and `G`
induce the same conjugation transformations on `e 𝔫`. -/
def nilOrbitEmbed : NilOrbit H 𝔫 ≃ NilOrbit G 𝔪 :=
  ((nilOrbitCongr (grpCentralizer_one _).symm (lieCentralizer_one _).symm).trans
    ((CentralizerIso.ofNonUnital e he H h𝔪 (b := 0) (b' := 0) fun _ _ _ _ => rfl).nilOrbitEquiv
      hH)).trans ((nilOrbitCongr (grpCentralizer_one _) (lieCentralizer_one _)).trans
        (nilOrbitCongrOfConj (embed_conj₁₂ e h𝔪 hHG) (embed_conj₂₁ e h𝔪 hGH)))

theorem nilOrbitEmbed_eq {b : LinearMap.BilinForm F A} {b' : LinearMap.BilinForm F A'}
    (hb : ∀ X ∈ 𝔫, ∀ Y ∈ 𝔫, b' (e X) (e Y) = b X Y) (O : NilOrbit H 𝔫) :
    nilOrbitEmbed e he h𝔪 hH hHG hGH O =
      nilOrbitCongrOfConj (embed_conj₁₂ e h𝔪 hHG) (embed_conj₂₁ e h𝔪 hGH)
        (nilOrbitCongr (grpCentralizer_one _) (lieCentralizer_one _)
          ((CentralizerIso.ofNonUnital e he H h𝔪 hb).nilOrbitEquiv hH
            (nilOrbitCongr (grpCentralizer_one _).symm (lieCentralizer_one _).symm O))) := rfl

theorem nilOrbitEmbed_mem_nilReg_iff (hG : ∀ g ∈ G, ∀ Y ∈ 𝔪, (g : A') * Y * (↑g⁻¹ : A') ∈ 𝔪)
    (O : NilOrbit H 𝔫) :
    nilOrbitEmbed e he h𝔪 hH hHG hGH O ∈ NilReg G 𝔪 ↔ O ∈ NilReg H 𝔫 := by
  have hG' : ∀ g ∈ H.map (unitsExt e), ∀ Y ∈ 𝔪, (g : A') * Y * (↑g⁻¹ : A') ∈ 𝔪 :=
    fun g hg Y hY => by
      obtain ⟨k, hk, h⟩ := embed_conj₁₂ e h𝔪 hHG g hg
      rw [h Y hY]; exact hG k hk Y hY
  rw [nilOrbitEmbed_eq e he h𝔪 hH hHG hGH (b := 0) (b' := 0) fun _ _ _ _ => rfl,
    nilOrbitCongrOfConj_mem_nilReg_iff _ _ hG']
  exact (nilOrbitCongr_mem_nilReg_iff _ _ _).trans
    (((CentralizerIso.ofNonUnital e he H h𝔪 _).nilOrbitEquiv_mem_nilReg_iff hH hG' _).trans
      (nilOrbitCongr_mem_nilReg_iff _ _ _))

variable {b : LinearMap.BilinForm F A} {b' : LinearMap.BilinForm F A'}
  (hb : ∀ X ∈ 𝔫, ∀ Y ∈ 𝔫, b' (e X) (e Y) = b X Y) (ψ : NontrivialAddChar F)
  (hu : ∀ O μ ν, IsOrbitMeasure H 𝔫 b ψ O μ → IsOrbitMeasure H 𝔫 b ψ O ν → μ = ν)

include hb hu in
/-- **`ĵ` along an injective non-unital algebra map** (Beuzart-Plessis, Astérisque 418, §1.8):
`ĵ_{e(𝔫), b'}(e O, e X) = ĵ_{𝔫, b}(O, X)` for `X ∈ 𝔫` regular semisimple. -/
theorem jHat_nilOrbitEmbed (hnd : (restrictForm 𝔪 b').Nondegenerate)
    (hopen : IsOpen {Z : ↥𝔫 | IsRegularSS 𝔫 (Z : A)})
    (O : NilOrbit H 𝔫) {X : A} (hX : X ∈ 𝔫) (hXr : IsRegularSS 𝔫 X) :
    jHat G 𝔪 b' ψ (nilOrbitEmbed e he h𝔪 hH hHG hGH O) (e X) = jHat H 𝔫 b ψ O X := by
  rw [nilOrbitEmbed_eq e he h𝔪 hH hHG hGH hb, jHat_nilOrbitCongrOfConj]
  exact (CentralizerIso.ofNonUnital e he H h𝔪 hb).jHat_map_of_eq_left hH ψ
    (grpCentralizer_one _).symm (lieCentralizer_one _).symm (grpCentralizer_one _)
    (lieCentralizer_one _) hnd hopen hu O hX hXr

include hb hu in
/-- Existence of orbit measures and `ĵ` transfers across an injective non-unital algebra map. -/
theorem exists_isOrbitMeasure_isJHat_nilOrbitEmbed_iff (O : NilOrbit H 𝔫) :
    ((∃ μ, IsOrbitMeasure G 𝔪 b' ψ (nilOrbitEmbed e he h𝔪 hH hHG hGH O) μ) ∧
      ∃ j, IsJHat G 𝔪 b' ψ (nilOrbitEmbed e he h𝔪 hH hHG hGH O) j) ↔
    ((∃ μ, IsOrbitMeasure H 𝔫 b ψ O μ) ∧ ∃ j, IsJHat H 𝔫 b ψ O j) := by
  let ι := CentralizerIso.ofNonUnital e he H h𝔪 hb
  have hu₁ : ∀ O' μ ν,
      IsOrbitMeasure (grpCentralizer H 1) (lieCentralizer 𝔫 (1 : Aˣ)) b ψ O' μ →
      IsOrbitMeasure _ _ b ψ O' ν → μ = ν := by
    rw [grpCentralizer_one, Units.val_one, lieCentralizer_one]; exact hu
  rw [nilOrbitEmbed_eq e he h𝔪 hH hHG hGH hb, isOrbitMeasure_nilOrbitCongrOfConj,
    isJHat_nilOrbitCongrOfConj]
  exact (exists_isOrbitMeasure_nilOrbitCongr_iff _ _ _ _ _).trans
    ((ι.exists_isOrbitMeasure_isJHat_iff hH ψ (ι.isOrbitMeasure_unique hH ψ hu₁) _).trans
      (exists_isOrbitMeasure_nilOrbitCongr_iff _ _ _ _ _))

end NonUnitalOrbits

end GSpinGGP
