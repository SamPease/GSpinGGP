/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviGLPart
import GSpinGGP.TraceFormula.FixCentralSummand
import GSpinGGP.TraceFormula.JHatIdealSumFactor

/-!
# `ĵ` under change of group, along algebra embeddings, and under rescaling by squares

Three elementary invariances of the functions `ĵ(O, ·)` (Beuzart-Plessis, Astérisque 418, §1.8;
Thesis §4.1.1), all consequences of the uniqueness of the objects defining them.

* `nilOrbitCongrOfConj`, `jHat_nilOrbitCongrOfConj`: a group enters `Nil(𝔪)`, the orbit measures and
  `ĵ` only through the transformations it induces on `𝔪`;
* `CentralizerIso.ofAlgHom`, `nilOrbitMapEquiv`, `jHat_nilOrbitMapEquiv`: for an injective algebra
  map `Φ : A → A'`, `ĵ_{Φ(𝔫), b'}(Φ O, Φ X) = ĵ_{𝔫, b' ∘ Φ}(O, X)`;
* `GGPData.jHat_scaleForm_sq`: on `𝔤_x`, multiplying the two factors of the trace form of
  `C(W) × C(V)` by squares `α²`, `β²` does not change `ĵ`, since `(α², β²) O = O` for the nilpotent
  orbits (`GGPData.nilScale_pair_sq_eq`, from `kottwitz_nilpotent_sq_smul`).
-/

noncomputable section

open Topology MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

set_option linter.style.haveILetI false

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

omit [PAdicField F] [TopologicalSpace A] [IsModuleTopology F A] [TopologicalSpace A']
  [IsModuleTopology F A'] in
/-- `Φ Y` is regular semisimple in `Φ(𝔫)` if and only if `Y` is in `𝔫`. -/
theorem isRegularSS_map_iff (Φ : A →ₐ[F] A') (hΦ : Function.Injective Φ) (𝔫 : LieSubalgebra F A)
    (Y : A) : IsRegularSS (𝔫.map Φ.toLieHom) (Φ Y) ↔ IsRegularSS 𝔫 Y := by
  have hc : ∀ Z, Φ Z ∈ lieCentralizer (𝔫.map Φ.toLieHom) (Φ Y) ↔ Z ∈ lieCentralizer 𝔫 Y :=
    fun Z => by
    rw [mem_lieCentralizer, mem_lieCentralizer]
    refine ⟨fun ⟨hZ, hZc⟩ => ⟨?_, hΦ (by rw [map_mul, map_mul]; exact hZc)⟩,
      fun ⟨hZ, hZc⟩ => ⟨(LieSubalgebra.mem_map _ _ _).mpr ⟨Z, hZ, rfl⟩,
        by rw [← map_mul, ← map_mul, hZc]⟩⟩
    obtain ⟨Z', hZ', e⟩ := (LieSubalgebra.mem_map _ _ _).mp hZ
    rw [← hΦ e]; exact hZ'
  have hex : ∀ {W}, W ∈ lieCentralizer (𝔫.map Φ.toLieHom) (Φ Y) → ∃ Z, Φ Z = W := fun hW => by
    obtain ⟨Z, -, e⟩ := (LieSubalgebra.mem_map _ _ _).mp (mem_lieCentralizer.mp hW).1
    exact ⟨Z, e⟩
  unfold IsRegularSS
  rw [isLieAbelian_iff_forall_commute, isLieAbelian_iff_forall_commute]
  refine and_congr ⟨fun h => isSS_of_isSS_algHom Φ hΦ h, fun h => isSS_algHom Φ h⟩
    ⟨fun h Z₁ hZ₁ Z₂ hZ₂ => ?_, fun h W₁ hW₁ W₂ hW₂ => ?_⟩
  · exact hΦ (by rw [map_mul, map_mul]; exact h _ ((hc Z₁).mpr hZ₁) _ ((hc Z₂).mpr hZ₂))
  · obtain ⟨Z₁, rfl⟩ := hex hW₁
    obtain ⟨Z₂, rfl⟩ := hex hW₂
    rw [← map_mul, ← map_mul, h Z₁ ((hc Z₁).mp hW₁) Z₂ ((hc Z₂).mp hW₂)]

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
    obtain ⟨r, hr⟩ := Φ.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hΦ)
    have hexp : ∀ Z, Φ (expA F Z) = expA F (Φ Z) := fun Z =>
      map_expA_of_leftInverse Φ.toLinearMap r (fun n => map_pow Φ _ n)
        (fun n => LinearMap.congr_fun hr _)
    refine ⟨Set.univ, Filter.univ_mem, fun X _ Y _ _ => ?_⟩
    change Φ _ = _
    unfold orbitMap
    rw [map_mul, map_mul, hexp, hexp, map_neg]
    rfl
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

section AlgHomOrbits

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]
  {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
  {A' : Type*} [Ring A'] [Algebra F A'] [TopologicalSpace A'] [Module.Finite F A']
  [IsModuleTopology F A']
  (Φ : A →ₐ[F] A') (hΦ : Function.Injective Φ) (H : Subgroup Aˣ) (𝔫 : LieSubalgebra F A)
  (hH : ∀ g ∈ H, ∀ Y ∈ 𝔫, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔫)

/-- `Nil(𝔫) ≃ Nil(Φ(𝔫))` for `H` and `Φ(H)` (`CentralizerIso.ofAlgHom`). -/
def nilOrbitMapEquiv : NilOrbit H 𝔫 ≃
    NilOrbit (H.map (Units.map Φ.toMonoidHom)) (𝔫.map Φ.toLieHom) :=
  (nilOrbitCongr (grpCentralizer_one _).symm (by rw [Units.val_one, lieCentralizer_one])).trans
    (((CentralizerIso.ofAlgHom Φ hΦ H 𝔫 0 0 fun _ _ => rfl).nilOrbitEquiv hH).trans
      (nilOrbitCongr (grpCentralizer_one _) (by rw [Units.val_one, lieCentralizer_one])))

theorem nilOrbitMapEquiv_mk (X : {X : A // X ∈ 𝔫 ∧ IsNilpotent X}) :
    nilOrbitMapEquiv Φ hΦ H 𝔫 hH (Quotient.mk _ X) =
      Quotient.mk _ ⟨Φ X.1, (LieSubalgebra.mem_map _ _ _).mpr ⟨X.1, X.2.1, rfl⟩, X.2.2.map Φ⟩ := by
  change nilOrbitCongr _ _ ((CentralizerIso.ofAlgHom Φ hΦ H 𝔫 0 0 fun _ _ => rfl).nilOrbitMap
    (nilOrbitCongr _ _ (Quotient.mk _ X))) = _
  rw [nilOrbitCongr_mk]
  exact nilOrbitCongr_mk _ _ _

include hH in
omit [PAdicField F] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]
  [TopologicalSpace A'] [Module.Finite F A'] [IsModuleTopology F A'] in
/-- `Φ(H)` preserves `Φ(𝔫)`. -/
theorem conj_mem_map_algHom :
    ∀ g ∈ H.map (Units.map Φ.toMonoidHom), ∀ Y ∈ 𝔫.map Φ.toLieHom,
      (g : A') * Y * (↑g⁻¹ : A') ∈ 𝔫.map Φ.toLieHom := by
  rintro _ ⟨h, hh, rfl⟩ _ hY
  obtain ⟨Y, hY', rfl⟩ := (LieSubalgebra.mem_map _ _ _).mp hY
  refine (LieSubalgebra.mem_map _ _ _).mpr ⟨_, hH h hh Y hY', ?_⟩
  change Φ _ = _
  rw [map_mul, map_mul]
  rfl

theorem nilOrbitMapEquiv_mem_nilReg_iff (O : NilOrbit H 𝔫) :
    nilOrbitMapEquiv Φ hΦ H 𝔫 hH O ∈ NilReg _ _ ↔ O ∈ NilReg _ _ :=
  (nilOrbitCongr_mem_nilReg_iff _ _ _).trans
    (((CentralizerIso.ofAlgHom Φ hΦ H 𝔫 0 0 fun _ _ => rfl).nilOrbitEquiv_mem_nilReg_iff hH
      (conj_mem_map_algHom Φ H 𝔫 hH) _).trans (nilOrbitCongr_mem_nilReg_iff _ _ _))

/-- **`ĵ_{Φ(𝔫), b'}(Φ O, Φ X) = ĵ_{𝔫, b' ∘ Φ}(O, X)`** for `X ∈ 𝔫` regular semisimple
(`CentralizerIso.jHat_map`), when `b'` is nondegenerate on `Φ(𝔫)`, the regular semisimple set of `𝔫`
is open and orbit measures on `𝔫` are unique. -/
theorem jHat_nilOrbitMapEquiv {b : LinearMap.BilinForm F A} {b' : LinearMap.BilinForm F A'}
    (hb : ∀ X Y, b' (Φ X) (Φ Y) = b X Y) (ψ : NontrivialAddChar F)
    (hnd : (restrictForm (𝔫.map Φ.toLieHom) b').Nondegenerate)
    (hopen : IsOpen {Z : ↥𝔫 | IsRegularSS 𝔫 (Z : A)})
    (hu : ∀ O μ ν, IsOrbitMeasure H 𝔫 b ψ O μ → IsOrbitMeasure H 𝔫 b ψ O ν → μ = ν)
    (O : NilOrbit H 𝔫) {X : A} (hX : X ∈ 𝔫) (hXr : IsRegularSS 𝔫 X) :
    jHat (H.map (Units.map Φ.toMonoidHom)) (𝔫.map Φ.toLieHom) b' ψ
        (nilOrbitMapEquiv Φ hΦ H 𝔫 hH O) (Φ X) = jHat H 𝔫 b ψ O X := by
  let ι := CentralizerIso.ofAlgHom Φ hΦ H 𝔫 b b' hb
  have e𝔤₀ : lieCentralizer 𝔫 ((1 : Aˣ) : A) = 𝔫 := by rw [Units.val_one, lieCentralizer_one]
  have e𝔤₁ : lieCentralizer (𝔫.map Φ.toLieHom) ((1 : A'ˣ) : A') = 𝔫.map Φ.toLieHom := by
    rw [Units.val_one, lieCentralizer_one]
  have eG₀ := grpCentralizer_one H
  have eG₁ := grpCentralizer_one (H.map (Units.map Φ.toMonoidHom))
  have hopen₀ : IsOpen {Z : ↥(lieCentralizer 𝔫 ((1 : Aˣ) : A)) |
      IsRegularSS (lieCentralizer 𝔫 ((1 : Aˣ) : A)) (Z : A)} := by rw [e𝔤₀]; exact hopen
  have hu₀ : ∀ O μ ν,
      IsOrbitMeasure (grpCentralizer H 1) (lieCentralizer 𝔫 ((1 : Aˣ) : A)) b ψ O μ →
      IsOrbitMeasure (grpCentralizer H 1) (lieCentralizer 𝔫 ((1 : Aˣ) : A)) b ψ O ν → μ = ν := by
    rw [eG₀, e𝔤₀]; exact hu
  have hc₁ := ι.continuous_linEquiv
  have hc₂ := ι.continuous_linEquiv_symm
  have hopen₁ : IsOpen {Z : ↥(lieCentralizer (𝔫.map Φ.toLieHom) ((1 : A'ˣ) : A')) |
      IsRegularSS (lieCentralizer (𝔫.map Φ.toLieHom) ((1 : A'ˣ) : A')) (Z : A')} := by
    convert hopen₀.preimage hc₂ using 1
    ext Z
    have := ι.isRegularSS_iff _ (ι.linEquiv.symm Z).2
    rw [← ι.linEquiv_apply, LinearEquiv.apply_symm_apply] at this
    exact this
  have hu₁ : ∀ O' μ ν, IsOrbitMeasure (grpCentralizer (H.map (Units.map Φ.toMonoidHom)) 1)
      (lieCentralizer (𝔫.map Φ.toLieHom) ((1 : A'ˣ) : A')) b' ψ O' μ →
      IsOrbitMeasure (grpCentralizer (H.map (Units.map Φ.toMonoidHom)) 1)
      (lieCentralizer (𝔫.map Φ.toLieHom) ((1 : A'ˣ) : A')) b' ψ O' ν → μ = ν := by
    intro O' μ ν hμ hν
    obtain ⟨O, rfl⟩ := (ι.nilOrbitEquiv hH).surjective O'
    have hid : ∀ ρ : Measure ↥(lieCentralizer (𝔫.map Φ.toLieHom) ((1 : A'ˣ) : A')),
        (ρ.map ι.linEquiv.symm).map ι.linEquiv = ρ := fun ρ => by
      rw [Measure.map_map hc₁.measurable hc₂.measurable,
        show (⇑ι.linEquiv ∘ ⇑ι.linEquiv.symm) = id from funext ι.linEquiv.apply_symm_apply,
        Measure.map_id]
    rw [← hid μ] at hμ ⊢
    rw [← hid ν] at hν ⊢
    rw [hu₀ O _ _ ((ι.isOrbitMeasure_map_iff hH ψ O _).mp hμ)
      ((ι.isOrbitMeasure_map_iff hH ψ O _).mp hν)]
  change jHat _ _ b' ψ (nilOrbitCongr eG₁ e𝔤₁ (ι.nilOrbitEquiv hH
    (nilOrbitCongr eG₀.symm e𝔤₀.symm O))) (ι.lin X) = _
  rw [jHat_nilOrbitCongr eG₁ e𝔤₁, ← jHat_nilOrbitCongr eG₀.symm e𝔤₀.symm _ ψ O X]
  exact ι.jHat_map hH ψ (by rw [e𝔤₁]; exact hnd) hopen₁ hu₁ _ X (by rw [e𝔤₀]; exact hX)
    (by rw [e𝔤₀]; exact hXr)

end AlgHomOrbits

/-! ## Rescaling the two factors of the trace form by squares -/

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] (d : GGPData F)

/-- The central unit `(a, c)` of `C(W) × C(V)`. -/
def scalarPairUnit {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) : d.ambientˣ where
  val := (algebraMap F _ a, algebraMap F _ c)
  inv := (algebraMap F _ a⁻¹, algebraMap F _ c⁻¹)
  val_inv := Prod.ext (by change algebraMap F _ a * algebraMap F _ a⁻¹ = 1
                          rw [← map_mul, mul_inv_cancel₀ ha, map_one])
    (by change algebraMap F _ c * algebraMap F _ c⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hc, map_one])
  inv_val := Prod.ext (by change algebraMap F _ a⁻¹ * algebraMap F _ a = 1
                          rw [← map_mul, inv_mul_cancel₀ ha, map_one])
    (by change algebraMap F _ c⁻¹ * algebraMap F _ c = 1
        rw [← map_mul, inv_mul_cancel₀ hc, map_one])

theorem scalar_mul_mem_lieCentralizer (a c : F) (x : d.ambient) {Y : d.ambient}
    (hY : Y ∈ lieCentralizer d.lie x) :
    ((algebraMap F _ a, algebraMap F _ c) : d.ambient) * Y ∈ lieCentralizer d.lie x := by
  obtain ⟨⟨h1, h2⟩, hYx⟩ := mem_lieCentralizer.mp hY
  refine mem_lieCentralizer.mpr ⟨⟨?_, ?_⟩, ?_⟩
  · change algebraMap F _ a * Y.1 ∈ gspin d.QW
    rw [← Algebra.smul_def]; exact (gspin d.QW).smul_mem a h1
  · change algebraMap F _ c * Y.2 ∈ gspin d.QV
    rw [← Algebra.smul_def]; exact (gspin d.QV).smul_mem c h2
  · exact ((d.commute_scalar a c x).symm.mul_right hYx).eq

/-- The trace form is balanced over the scalars `F × F`. -/
theorem bilin_scalar_mul (a c : F) (Y Z : d.ambient) :
    d.bilin (((algebraMap F _ a, algebraMap F _ c) : d.ambient) * Y) Z =
      d.bilin Y (((algebraMap F _ a, algebraMap F _ c) : d.ambient) * Z) := by
  rw [bilin_apply, bilin_apply, (d.commute_scalar a c Y).eq, mul_assoc]

/-- **Nilpotent orbits of `𝔤_x` are stable under `(α², β²)`**: apply `kottwitz_nilpotent_sq_smul` to
`α` and `β`, and take the first component of one conjugating element and the second of the other. -/
theorem nilScale_pair_sq_eq (x : ↥d.G) (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) {α β : F}
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hc : ∀ a : d.ambient, ((algebraMap F _ (α ^ 2), algebraMap F _ (β ^ 2)) : d.ambient) * a =
      a * (algebraMap F _ (α ^ 2), algebraMap F _ (β ^ 2)))
    (hc𝔤 : ∀ Y ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient),
      ((algebraMap F _ (α ^ 2), algebraMap F _ (β ^ 2)) : d.ambient) * Y ∈
        lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
    (O : NilOrbit (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))) :
    nilScale _ hc hc𝔤 O = O := by
  induction O using Quotient.inductionOn with | h N => ?_
  rw [nilScale_mk]
  obtain ⟨h₁, hx₁, hN₁⟩ := kottwitz_nilpotent_sq_smul d x hx N.2.1 N.2.2 hα
  obtain ⟨h₂, hx₂, hN₂⟩ := kottwitz_nilpotent_sq_smul d x hx N.2.1 N.2.2 hβ
  set h : ↥d.G := d.pair (d.fst h₁, d.snd h₂)
  refine Eq.symm (Quotient.sound (show ∃ g ∈ grpCentralizer d.G x, _ from
    ⟨(h : d.ambientˣ), Subgroup.mem_inf.mpr ⟨h.2,
      Subgroup.mem_centralizer_singleton_iff.mpr (Units.ext (Prod.ext ?_ ?_))⟩, ?_⟩))
  · exact congrArg (fun g : ↥d.G => ((g : d.ambientˣ) : d.ambient).1) hx₁
  · exact congrArg (fun g : ↥d.G => ((g : d.ambientˣ) : d.ambient).2) hx₂
  · refine Prod.ext ?_ ?_
    · refine (congrArg Prod.fst hN₁).trans ?_
      exact Algebra.smul_def _ _
    · refine (congrArg Prod.snd hN₂).trans ?_
      exact Algebra.smul_def _ _

/-- Orbit measures on `(G_x, 𝔤_x)` for the form `b((a, c) ·, ·)` are unique. -/
theorem isOrbitMeasure_unique_scaleForm (ψ : NontrivialAddChar F) (x : ↥d.G)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0)
    (O : NilOrbit (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)))
    (μ ν : Measure ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)))
    (hμ : IsOrbitMeasure _ _ (scaleForm d.bilin (algebraMap F _ a, algebraMap F _ c)) ψ O μ)
    (hν : IsOrbitMeasure _ _ (scaleForm d.bilin (algebraMap F _ a, algebraMap F _ c)) ψ O ν) :
    μ = ν := by
  let v := d.scalarPairUnit ha hc
  have hvc : ∀ z : d.ambient, (v : d.ambient) * z = z * v := fun z => (d.commute_scalar a c z).eq
  have hv := fun Y hY =>
    d.scalar_mul_mem_lieCentralizer a c ((x : d.ambientˣ) : d.ambient) (Y := Y) hY
  have hv' := fun Y hY =>
    d.scalar_mul_mem_lieCentralizer a⁻¹ c⁻¹ ((x : d.ambientˣ) : d.ambient) (Y := Y) hY
  have key := isOrbitMeasure_scale_iff (G := grpCentralizer d.G x) (b := d.bilin) ψ v hvc hv hv'
    (d.bilin_scalar_mul a c) O
  have hinj : ∀ ρ : Measure ↥(lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)),
      (ρ.map (scaleEquiv v hv hv')).map (scaleEquiv v hv hv').symm = ρ := fun ρ => by
    rw [Measure.map_map (continuous_scaleEquiv_symm v hv hv').measurable
      (continuous_scaleEquiv v hv hv').measurable,
      show (⇑(scaleEquiv v hv hv').symm ∘ ⇑(scaleEquiv v hv hv')) = id from
        funext (scaleEquiv v hv hv').symm_apply_apply, Measure.map_id]
  rw [← hinj μ, ← hinj ν, isOrbitMeasure_unique d ψ x hx _ _ _ ((key μ).mpr hμ) ((key ν).mpr hν)]

/-- **`ĵ` on `(G_x, 𝔤_x)` does not change when the two factors of the trace form are multiplied by
squares** `α²`, `β²` (`jHat_scale` and `nilScale_pair_sq_eq`). -/
theorem jHat_scaleForm_sq (ψ : NontrivialAddChar F) (x : ↥d.G)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) {α β : F} (hα : α ≠ 0) (hβ : β ≠ 0)
    (O : NilOrbit (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)))
    {X : d.ambient} (hX : X ∈ lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
    (hXr : IsRegularSS (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient)) X) :
    jHat (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
        (scaleForm d.bilin (algebraMap F _ (α ^ 2), algebraMap F _ (β ^ 2))) ψ O X =
      jHat (grpCentralizer d.G x) (lieCentralizer d.lie ((x : d.ambientˣ) : d.ambient))
        d.bilin ψ O X := by
  have hα2 := pow_ne_zero 2 hα
  have hβ2 := pow_ne_zero 2 hβ
  let v := d.scalarPairUnit hα2 hβ2
  have hvc : ∀ z : d.ambient, (v : d.ambient) * z = z * v := fun z =>
    (d.commute_scalar (α ^ 2) (β ^ 2) z).eq
  have hv := fun Y hY =>
    d.scalar_mul_mem_lieCentralizer (α ^ 2) (β ^ 2) ((x : d.ambientˣ) : d.ambient) (Y := Y) hY
  have hv' := fun Y hY => d.scalar_mul_mem_lieCentralizer (α ^ 2)⁻¹ (β ^ 2)⁻¹
    ((x : d.ambientˣ) : d.ambient) (Y := Y) hY
  refine (jHat_scale ψ v hvc hv hv' (d.bilin_scalar_mul _ _)
    (restrictForm_lieCentralizer_nondegenerate d x hx)
    (isOpen_setOf_isRegularSS_lieCentralizer d x hx)
    (fun O' μ ν hμ hν => isOrbitMeasure_unique d ψ x hx O' μ ν hμ hν) O X hX hXr).trans ?_
  exact congrArg (fun O => jHat _ _ _ ψ O X) (d.nilScale_pair_sq_eq x hx hα hβ hvc hv O)

end GGPData

end GSpinGGP
