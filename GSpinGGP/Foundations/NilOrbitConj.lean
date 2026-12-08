/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.InducedOrbit

/-!
# Conjugating a nilpotent orbit of a centralizer

For `x ∈ G(F)` and `g ∈ Γ_{x′} = {g ∈ G(F) | g x g⁻¹ = x′}`, Waldspurger (arXiv 0904.0314,
§2.3, p. 15) writes `O ↦ gO` for the map `Nil(𝔤_x) → Nil(𝔤_{x′})` induced by conjugation by `g`,
and notes that `Γ_{x′}` is a principal homogeneous space under `Z_G(x)(F)`.  As sets of elements,
`gO` does not depend on the choice of `g ∈ Γ_{x′}`: two choices differ by an element of the
centralizer `G_x(F)`, which preserves every orbit of `G_x(F)`.

## Main results

* `conjAd_image_nilOrbitSet`: conjugation by an element of `G` preserves the elements of a
  `G`-orbit in `Nil(𝔤)`.
* `conjAd_image_nilOrbitSet_eq_of_conj_eq`: for `g, g′ ∈ G` with `g x g⁻¹ = g′ x g′⁻¹` and
  `O ∈ Nil(𝔤_x)`, `g O g⁻¹ = g′ O g′⁻¹` as sets.
* `exists_nilOrbit_conjAd_image`: for `y = g x g⁻¹`, `g O g⁻¹` is an orbit `O′ ∈ Nil(𝔤_y)`,
  regular iff `O` is (through `isRegularNil_algEquiv_iff`, for any algebra automorphism carrying
  one Lie subalgebra onto another).
* `conjAd_image_nilOrbitSet_of_forall_nilReg`: a statement about every regular orbit at
  `g x g⁻¹` applies to `g O g⁻¹` for a regular orbit `O` at `x`.
* `isInducedFrom_conjAd_image_iff`: `[O : O_M] = 1` is transported by conjugation.
-/

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] {A : Type*} [Ring A] [Algebra F A]

/-- **Conjugation by `G` preserves the elements of a `G`-orbit** of nilpotent elements of `𝔤`,
when conjugation by `G` preserves `𝔤`. -/
theorem conjAd_image_nilOrbitSet {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) (O : NilOrbit G 𝔤) {h : Aˣ}
    (hh : h ∈ G) :
    conjAd F h '' (Subtype.val '' nilOrbitSet O) = Subtype.val '' nilOrbitSet O := by
  -- one inclusion, for any element of `G`
  have hsub : ∀ k ∈ G,
      conjAd F k '' (Subtype.val '' nilOrbitSet O) ⊆ Subtype.val '' nilOrbitSet O := by
    rintro k hk _ ⟨_, ⟨Y, ⟨hYn, hYO⟩, rfl⟩, rfl⟩
    have hmem : (k : A) * (Y : A) * (↑k⁻¹ : A) ∈ 𝔤 := hG k hk Y Y.property
    have hnil : IsNilpotent ((k : A) * (Y : A) * (↑k⁻¹ : A)) := hYn.map (conjAd F k)
    refine ⟨⟨_, hmem⟩, ⟨hnil, ?_⟩, rfl⟩
    rw [← hYO]
    exact Quotient.sound ⟨k⁻¹, G.inv_mem hk, by simp [mul_assoc]⟩
  refine (hsub h hh).antisymm fun Y hY => ⟨conjAd F h⁻¹ Y, hsub h⁻¹ (G.inv_mem hh) ⟨Y, hY, rfl⟩,
    by simp [mul_assoc]⟩

/-- **`gO` does not depend on the choice of `g ∈ Γ_{x′}`** (Waldspurger, arXiv 0904.0314, §2.3,
p. 15): for `g, g′ ∈ G` with `g x g⁻¹ = g′ x g′⁻¹` and `O` a `G_x(F)`-orbit in `Nil(𝔤_x)`, the
conjugates `g O g⁻¹` and `g′ O g′⁻¹` are the same set (`g′⁻¹ g ∈ G_x(F)`,
`conjAd_image_nilOrbitSet`). -/
theorem conjAd_image_nilOrbitSet_eq_of_conj_eq {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) {x g g' : Aˣ} (hg : g ∈ G)
    (hg' : g' ∈ G) (hgg' : g * x * g⁻¹ = g' * x * g'⁻¹)
    (O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 (x : A))) :
    conjAd F g '' (Subtype.val '' nilOrbitSet O) =
      conjAd F g' '' (Subtype.val '' nilOrbitSet O) := by
  have hk : g'⁻¹ * g ∈ grpCentralizer G x := by
    refine ⟨G.mul_mem (G.inv_mem hg') hg, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    calc g'⁻¹ * g * x = g'⁻¹ * (g * x * g⁻¹) * g := by group
      _ = g'⁻¹ * (g' * x * g'⁻¹) * g := by rw [hgg']
      _ = x * (g'⁻¹ * g) := by group
  have hcomp : (conjAd F g : A → A) = conjAd F g' ∘ conjAd F (g'⁻¹ * g) := by
    ext Y
    simp [mul_assoc]
  rw [hcomp, Set.image_comp, conjAd_image_nilOrbitSet
    (fun k hk Y hY => conj_mem_lieCentralizer hG hk hY) O hk]

/-- **Conjugating an element of a centralizer**: if `Y ∈ 𝔤′_x` and `u Y u⁻¹ ∈ 𝔤`, then
`u Y u⁻¹ ∈ 𝔤_{u x u⁻¹}`. -/
theorem conjAd_mem_lieCentralizer {𝔤 𝔤' : LieSubalgebra F A} {u x : Aˣ} {Y : A}
    (hY : Y ∈ lieCentralizer 𝔤' (x : A)) (h : conjAd F u Y ∈ 𝔤) :
    conjAd F u Y ∈ lieCentralizer 𝔤 ((u * x * u⁻¹ : Aˣ) : A) := by
  refine mem_lieCentralizer.mpr ⟨h, ?_⟩
  have hx : ((u * x * u⁻¹ : Aˣ) : A) = conjAd F u (x : A) := by simp
  rw [hx, ← map_mul, ← map_mul, (mem_lieCentralizer.mp hY).2]

/-! ### Transport of the centralizer data along an algebra automorphism -/

section AlgEquiv

variable (φ : A ≃ₐ[F] A) {𝔥 𝔥' : LieSubalgebra F A} (h : ∀ X, φ X ∈ 𝔥' ↔ X ∈ 𝔥)
include h

/-- An algebra automorphism `φ` carrying `𝔥` onto `𝔥'` carries the centralizer `𝔥_X` onto
`𝔥'_{φ X}`. -/
theorem map_lieCentralizer_algEquiv (X : A) :
    (lieCentralizer 𝔥 X).toSubmodule.map φ.toLinearMap =
      (lieCentralizer 𝔥' (φ X)).toSubmodule := by
  ext Z
  simp only [Submodule.mem_map, LieSubalgebra.mem_toSubmodule, mem_lieCentralizer,
    AlgEquiv.toLinearMap_apply]
  constructor
  · rintro ⟨Y, ⟨hY, hc⟩, rfl⟩
    exact ⟨(h Y).2 hY, by rw [← map_mul, ← map_mul, hc]⟩
  · rintro ⟨hZ, hc⟩
    refine ⟨φ.symm Z, ⟨(h _).1 (by simpa using hZ), φ.injective ?_⟩, by simp⟩
    simp [map_mul, hc]

/-- `dim 𝔥'_{φ X} = dim 𝔥_X`. -/
theorem finrank_lieCentralizer_algEquiv (X : A) :
    Module.finrank F ↥(lieCentralizer 𝔥' (φ X)) = Module.finrank F ↥(lieCentralizer 𝔥 X) := by
  have := LinearEquiv.finrank_map_eq φ.toLinearEquiv (lieCentralizer 𝔥 X).toSubmodule
  rw [show (lieCentralizer 𝔥 X).toSubmodule.map (φ.toLinearEquiv : A →ₗ[F] A) =
    (lieCentralizer 𝔥' (φ X)).toSubmodule from map_lieCentralizer_algEquiv φ h X] at this
  exact this

/-- `rank 𝔥' = rank 𝔥`. -/
theorem lieRank_algEquiv : lieRank 𝔥' = lieRank 𝔥 := by
  have hbij : Function.Bijective (fun X : ↥𝔥 => (⟨φ X, (h X).2 X.property⟩ : ↥𝔥')) :=
    ⟨fun X₁ X₂ e => Subtype.ext (φ.injective (congrArg Subtype.val e)), fun X' =>
      ⟨⟨φ.symm X', (h _).1 (by simp [X'.property])⟩, Subtype.ext (by simp)⟩⟩
  unfold lieRank
  rw [← (Equiv.ofBijective _ hbij).iInf_comp]
  exact iInf_congr fun X => finrank_lieCentralizer_algEquiv φ h X

/-- Regular nilpotent elements correspond under `φ`. -/
theorem isRegularNil_algEquiv_iff (X : A) : IsRegularNil 𝔥' (φ X) ↔ IsRegularNil 𝔥 X := by
  unfold IsRegularNil
  rw [h, IsNilpotent.map_iff φ.injective, finrank_lieCentralizer_algEquiv φ h,
    lieRank_algEquiv φ h]

end AlgEquiv

/-! ### Conjugating the centralizer data from `x` to `g x g⁻¹` -/

/-- For `g ∈ G` (conjugation by `G` preserving `𝔤`) and `y = g x g⁻¹`:
`g X g⁻¹ ∈ 𝔤_y ↔ X ∈ 𝔤_x`. -/
theorem conjAd_mem_lieCentralizer_iff {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) {x g y : Aˣ} (hg : g ∈ G)
    (hy : g * x * g⁻¹ = y) (X : A) :
    conjAd F g X ∈ lieCentralizer 𝔤 (y : A) ↔ X ∈ lieCentralizer 𝔤 (x : A) := by
  subst hy
  refine ⟨fun hX => ?_, fun hX =>
    conjAd_mem_lieCentralizer hX (hG g hg X (mem_lieCentralizer.1 hX).1)⟩
  have h1 := conjAd_mem_lieCentralizer (u := g⁻¹) hX
    (hG g⁻¹ (G.inv_mem hg) _ (mem_lieCentralizer.1 hX).1)
  have e1 : conjAd F g⁻¹ (conjAd F g X) = X := by simp [mul_assoc]
  have e2 : g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x := by group
  rwa [e1, e2] at h1

/-- For `g ∈ G` and `y = g x g⁻¹`: `g k g⁻¹ ∈ G_y ↔ k ∈ G_x`. -/
theorem conj_mem_grpCentralizer_iff {G : Subgroup Aˣ} {x g y : Aˣ} (hg : g ∈ G)
    (hy : g * x * g⁻¹ = y) (k : Aˣ) :
    g * k * g⁻¹ ∈ grpCentralizer G y ↔ k ∈ grpCentralizer G x := by
  subst hy
  simp only [grpCentralizer, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  refine and_congr ⟨fun hk => ?_, fun hk => G.mul_mem (G.mul_mem hg hk) (G.inv_mem hg)⟩ ?_
  · simpa [mul_assoc] using G.mul_mem (G.mul_mem (G.inv_mem hg) hk) hg
  · exact ⟨fun e => by simpa [mul_assoc] using e.map (MulAut.conj g⁻¹),
      fun e => by simpa using e.map (MulAut.conj g)⟩

/-- The elements of the orbit of `X` are the conjugates `k X k⁻¹`, `k ∈ H` (when conjugation by
`H` preserves `𝔥`). -/
theorem image_val_nilOrbitSet_mk {H : Subgroup Aˣ} {𝔥 : LieSubalgebra F A}
    (hH : ∀ g ∈ H, ∀ Y ∈ 𝔥, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔥)
    (X : {X : A // X ∈ 𝔥 ∧ IsNilpotent X}) :
    Subtype.val '' nilOrbitSet (Quotient.mk (nilSetoid H 𝔥) X) =
      {Z | ∃ k ∈ H, conjAd F k X.val = Z} := by
  ext Z
  constructor
  · rintro ⟨Y, ⟨hYn, hYO⟩, rfl⟩
    obtain ⟨k, hk, e⟩ := Quotient.exact hYO
    refine ⟨k⁻¹, H.inv_mem hk, ?_⟩
    rw [conjAd_apply, ← e]
    simp [mul_assoc]
  · rintro ⟨k, hk, rfl⟩
    have hnil : IsNilpotent (conjAd F k X.val) := X.property.2.map (conjAd F k)
    refine ⟨⟨_, hH k hk _ X.property.1⟩, ⟨hnil, Quotient.sound ⟨k⁻¹, H.inv_mem hk, ?_⟩⟩, rfl⟩
    simp [mul_assoc]

/-- **Conjugation by `g ∈ G(F)` carries the nilpotent orbits at `x` to those at `g x g⁻¹`**
(Waldspurger, arXiv 0904.0314, §2.3, p. 15, the map `O ↦ gO`): for `y = g x g⁻¹` and an orbit
`O` of `G_x(F)` in `Nil(𝔤_x)`, the set `g O g⁻¹` is an orbit `O'` of `G_y(F)` in `Nil(𝔤_y)`, and
`O'` is regular iff `O` is. -/
theorem exists_nilOrbit_conjAd_image {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) {x g y : Aˣ} (hg : g ∈ G)
    (hy : g * x * g⁻¹ = y)
    (O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 (x : A))) :
    ∃ O' : NilOrbit (grpCentralizer G y) (lieCentralizer 𝔤 (y : A)),
      Subtype.val '' nilOrbitSet O' = conjAd F g '' (Subtype.val '' nilOrbitSet O) ∧
        (O' ∈ NilReg _ _ ↔ O ∈ NilReg _ _) := by
  induction O using Quotient.inductionOn with | h X => ?_
  have hX' : conjAd F g X.val ∈ lieCentralizer 𝔤 (y : A) :=
    (conjAd_mem_lieCentralizer_iff hG hg hy X.val).2 X.property.1
  have hGx : ∀ k ∈ grpCentralizer G x, ∀ Y ∈ lieCentralizer 𝔤 (x : A),
      (k : A) * Y * (↑k⁻¹ : A) ∈ lieCentralizer 𝔤 (x : A) := fun k hk Y hY =>
    conj_mem_lieCentralizer hG hk hY
  have hGy : ∀ k ∈ grpCentralizer G y, ∀ Y ∈ lieCentralizer 𝔤 (y : A),
      (k : A) * Y * (↑k⁻¹ : A) ∈ lieCentralizer 𝔤 (y : A) := fun k hk Y hY =>
    conj_mem_lieCentralizer hG hk hY
  let X' : {X : A // X ∈ lieCentralizer 𝔤 (y : A) ∧ IsNilpotent X} :=
    ⟨_, hX', X.property.2.map (conjAd F g)⟩
  refine ⟨Quotient.mk _ X', ?_, ?_⟩
  · rw [image_val_nilOrbitSet_mk hGy, image_val_nilOrbitSet_mk hGx]
    ext Z
    constructor
    · rintro ⟨k', hk', rfl⟩
      refine ⟨conjAd F (g⁻¹ * k' * g) X.val, ⟨g⁻¹ * k' * g, ?_, rfl⟩, ?_⟩
      · rw [← conj_mem_grpCentralizer_iff hg hy]
        simpa [mul_assoc] using hk'
      · simp [X', mul_assoc]
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨g * k * g⁻¹, (conj_mem_grpCentralizer_iff hg hy k).2 hk, ?_⟩
      simp [X', mul_assoc]
  · exact (mk_mem_nilReg_iff hGy X').trans ((isRegularNil_algEquiv_iff (conjAd F g)
      (conjAd_mem_lieCentralizer_iff hG hg hy) X.val).trans (mk_mem_nilReg_iff hGx X).symm)

/-- **`[O : O_M] = 1` is transported by conjugation**: for `g` a unit of a finite-dimensional
algebra `A` with its module topology, `[g O g⁻¹ : g O_M g⁻¹] = 1` (for `g 𝔲 g⁻¹`) iff
`[O : O_M] = 1` (for `𝔲`).  The conjugate `g 𝔲 g⁻¹` is in general not the `𝔲` of a parabolic
containing `M` (unless `g` normalizes `𝔲`). -/
theorem isInducedFrom_conjAd_image_iff [TopologicalSpace A] [IsTopologicalRing F]
    [IsModuleTopology F A] (g : Aˣ) {𝔲 O O' : Set A} :
    IsInducedFrom (conjAd F g '' 𝔲) (conjAd F g '' O) (conjAd F g '' O') ↔
      IsInducedFrom 𝔲 O O' :=
  haveI := IsModuleTopology.toContinuousAdd F A
  isInducedFrom_image_iff (conjAd F g).toAddEquiv
    (IsModuleTopology.continuous_of_linearMap (conjAd F g).toLinearMap)
    (IsModuleTopology.continuous_of_linearMap (conjAd F g).symm.toLinearMap)

/-- **A statement about every regular orbit at `g x g⁻¹` applies to `g O g⁻¹`** for a regular
orbit `O` at `x` (`exists_nilOrbit_conjAd_image`).  This is the form in which a fact about the
regular nilpotent orbits of `𝔤_y` (such as Waldspurger, arXiv 0904.0314, §2.3, p. 17) is applied
to the conjugate `g O g⁻¹` of an orbit chosen at `x`. -/
theorem conjAd_image_nilOrbitSet_of_forall_nilReg {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    (hG : ∀ g ∈ G, ∀ Y ∈ 𝔤, (g : A) * Y * (↑g⁻¹ : A) ∈ 𝔤) {x g y : Aˣ} (hg : g ∈ G)
    (hy : g * x * g⁻¹ = y) {O : NilOrbit (grpCentralizer G x) (lieCentralizer 𝔤 (x : A))}
    (hO : O ∈ NilReg _ _) {P : Set A → Prop}
    (hP : ∀ O' ∈ NilReg (grpCentralizer G y) (lieCentralizer 𝔤 (y : A)),
      P (Subtype.val '' nilOrbitSet O')) :
    P (conjAd F g '' (Subtype.val '' nilOrbitSet O)) := by
  obtain ⟨O', hset, hreg⟩ := exists_nilOrbit_conjAd_image hG hg hy O
  exact hset ▸ hP O' (hreg.2 hO)

end GSpinGGP
