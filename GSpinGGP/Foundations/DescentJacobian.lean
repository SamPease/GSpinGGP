/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.NearCentralizer

/-!
# The Jacobian `η_x^G` of semisimple descent

Let `A` be a finite-dimensional algebra over a local field `F`, `𝔤 ⊆ A` a Lie subalgebra and
`x ∈ Aˣ`.  For a unit `y` commuting with `x` such that `Ad y` preserves `𝔤`, the operator
`1 − Ad y` of `𝔤` preserves `𝔤_x = {Y ∈ 𝔤 : x Y = Y x}`, and

  `η_x^G(y) = |det(1 − Ad y)|_{𝔤/𝔤_x}|_F`  (`descentJac`)

is the Jacobian of the map `Ω_x ×^{Z_G(x)(F)} G(F) → G(F)`, `(y, g) ↦ g⁻¹ y g`, of semisimple
descent (Beuzart-Plessis, Astérisque 418, (3.2.4), p. 63).  It is `0` when `y` does not commute
with `x` or `Ad y` does not preserve `𝔤`.

* `descentJac_ne_zero_iff`: `η_x^G(y) ≠ 0` iff every `Y ∈ 𝔤` with `Y − y Y y⁻¹ ∈ 𝔤_x` lies in
  `𝔤_x` (`1 − Ad y` is injective on `𝔤/𝔤_x`).
* `IsGoodDomain`: BP's `G`-good open subsets of `Z_G(x)(F)` (3.2.3), as open and closed
  invariant subsets with `η_x^G ≠ 0` and the rigidity clause.
* `exists_isOpen_descentJac_ne_zero`: for `x` semisimple there is an open `S ∋ x` of `A`, stable
  under conjugation by the units commuting with `x`, such that `η_x^G(y) ≠ 0` for every unit
  `y ∈ S` commuting with `x` with `Ad y` preserving `𝔤` (the clause "`η_x^G(y) ≠ 0` for all
  `y ∈ Ω_x`" of a `G`-good neighbourhood, BP p. 63).  `S` is the set of
  `exists_isOpen_centralizer_le`.  In particular `η_x^G(x) ≠ 0` (`descentJac_self_ne_zero`).
-/

noncomputable section

open Module

namespace GSpinGGP

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Def

variable {F : Type*} [NontriviallyNormedField F] {A : Type*} [Ring A] [Algebra F A]

/-- `𝔤_x = {Y ∈ 𝔤 : x Y = Y x}`, as a submodule of `𝔤`. -/
def lieCentralizerIn (𝔤 : LieSubalgebra F A) (x : A) : Submodule F 𝔤.toSubmodule :=
  LinearMap.ker ((LinearMap.mulLeft F x - LinearMap.mulRight F x) ∘ₗ 𝔤.toSubmodule.subtype)

theorem mem_lieCentralizerIn {𝔤 : LieSubalgebra F A} {x : A} {Y : 𝔤.toSubmodule} :
    Y ∈ lieCentralizerIn 𝔤 x ↔ x * (Y : A) = (Y : A) * x := by
  simp [lieCentralizerIn, sub_eq_zero]

/-- `1 − Ad y` on `𝔤`, for `Ad y` preserving `𝔤`. -/
def oneSubConjOn (𝔤 : LieSubalgebra F A) (y : Aˣ)
    (h : ∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) : Module.End F 𝔤.toSubmodule :=
  1 - (conjAd F y).toLinearEquiv.toLinearMap.restrict h

theorem coe_oneSubConjOn_apply (𝔤 : LieSubalgebra F A) (y : Aˣ)
    (h : ∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) (Y : 𝔤.toSubmodule) :
    (oneSubConjOn 𝔤 y h Y : A) = (Y : A) - (y : A) * Y * ((y⁻¹ : Aˣ) : A) := rfl

/-- `1 − Ad y` preserves `𝔤_x` when `y` commutes with `x`. -/
theorem le_comap_oneSubConjOn {𝔤 : LieSubalgebra F A} {x y : Aˣ}
    (h : ∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) (hxy : Commute (y : A) x) :
    lieCentralizerIn 𝔤 x ≤ (lieCentralizerIn 𝔤 x).comap (oneSubConjOn 𝔤 y h) := by
  intro Y hY
  rw [Submodule.mem_comap, mem_lieCentralizerIn, coe_oneSubConjOn_apply]
  rw [mem_lieCentralizerIn] at hY
  have h1 : (x : A) * y = y * x := hxy.eq.symm
  have h2 : (x : A) * ((y⁻¹ : Aˣ) : A) = ((y⁻¹ : Aˣ) : A) * x :=
    (Commute.units_inv_left hxy).eq.symm
  have e : (x : A) * ((y : A) * Y * ((y⁻¹ : Aˣ) : A)) = (y : A) * Y * ((y⁻¹ : Aˣ) : A) * x := by
    calc (x : A) * ((y : A) * Y * ((y⁻¹ : Aˣ) : A))
        = ((x : A) * y) * Y * ((y⁻¹ : Aˣ) : A) := by simp only [mul_assoc]
      _ = (y : A) * ((x : A) * Y) * ((y⁻¹ : Aˣ) : A) := by rw [h1]; simp only [mul_assoc]
      _ = (y : A) * Y * ((x : A) * ((y⁻¹ : Aˣ) : A)) := by rw [hY]; simp only [mul_assoc]
      _ = _ := by rw [h2]; simp only [mul_assoc]
  rw [mul_sub, sub_mul, hY, e]

end Def

section Jacobian

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] {A : Type*} [Ring A]
  [Algebra F A]

open Classical in
/-- **The Jacobian of semisimple descent** `η_x^G(y) = |det(1 − Ad y)|_{𝔤/𝔤_x}|_F`
(Beuzart-Plessis, Astérisque 418, (3.2.4), p. 63), for a unit `y` commuting with `x` with `Ad y`
preserving `𝔤`; `0` otherwise. -/
def descentJac (𝔤 : LieSubalgebra F A) (x y : Aˣ) : ℝ :=
  if h : (∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) ∧ Commute (y : A) x then
    absF (LinearMap.det ((lieCentralizerIn 𝔤 x).mapQ (lieCentralizerIn 𝔤 x)
      (oneSubConjOn 𝔤 y h.1) (le_comap_oneSubConjOn h.1 h.2)))
  else 0

theorem descentJac_nonneg (𝔤 : LieSubalgebra F A) (x y : Aˣ) : 0 ≤ descentJac 𝔤 x y := by
  unfold descentJac
  split_ifs with h
  · by_cases h0 : LinearMap.det ((lieCentralizerIn 𝔤 x).mapQ (lieCentralizerIn 𝔤 x)
        (oneSubConjOn 𝔤 y h.1) (le_comap_oneSubConjOn h.1 h.2)) = 0
    · rw [h0, absF_zero]
    · exact (absF_pos h0).le
  · exact le_rfl

variable [FiniteDimensional F A]

/-- **`η_x^G(y) ≠ 0` iff `1 − Ad y` is injective on `𝔤/𝔤_x`**: every `Y ∈ 𝔤` with
`Y − y Y y⁻¹` commuting with `x` commutes with `x`. -/
theorem descentJac_ne_zero_iff {𝔤 : LieSubalgebra F A} {x y : Aˣ}
    (h : ∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) (hxy : Commute (y : A) x) :
    descentJac 𝔤 x y ≠ 0 ↔ ∀ Y ∈ 𝔤,
      (x : A) * (Y - (y : A) * Y * ((y⁻¹ : Aˣ) : A)) =
        (Y - (y : A) * Y * ((y⁻¹ : Aˣ) : A)) * x → (x : A) * Y = Y * x := by
  set N := lieCentralizerIn 𝔤 (x : A)
  set f := N.mapQ N (oneSubConjOn 𝔤 y h) (le_comap_oneSubConjOn h hxy) with hf
  have hJ : descentJac 𝔤 x y = absF (LinearMap.det f) := by
    unfold descentJac
    rw [dite_eq_left_of_eq_true (eq_true ⟨h, hxy⟩)]
  have habs : absF (LinearMap.det f) ≠ 0 ↔ LinearMap.det f ≠ 0 :=
    ⟨fun h0 hd => h0 (by rw [hd, absF_zero]), fun hd => (absF_pos hd).ne'⟩
  have hdet : LinearMap.det f ≠ 0 ↔ Function.Injective f := by
    rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff]
    exact ⟨fun hb => hb.1, fun hi => ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩⟩
  have hinj : Function.Injective f ↔ N.comap (oneSubConjOn 𝔤 y h) ≤ N := by
    rw [← LinearMap.ker_eq_bot, hf, Submodule.ker_mapQ, ← LinearMap.le_ker_iff_map,
      Submodule.ker_mkQ]
  rw [hJ, habs, hdet, hinj]
  constructor
  · intro hle Y hY hZ
    have := hle (show (⟨Y, hY⟩ : 𝔤.toSubmodule) ∈ N.comap (oneSubConjOn 𝔤 y h) by
      rw [Submodule.mem_comap, mem_lieCentralizerIn, coe_oneSubConjOn_apply]
      exact hZ)
    exact mem_lieCentralizerIn.mp this
  · intro H Y hY
    rw [Submodule.mem_comap, mem_lieCentralizerIn, coe_oneSubConjOn_apply] at hY
    exact mem_lieCentralizerIn.mpr (H Y Y.property hY)

variable [TopologicalSpace A] [IsModuleTopology F A]

/-- **`η_x^G ≠ 0` near a semisimple `x`** (the clause "`η_x^G(y) ≠ 0` for all `y ∈ Ω_x`" of a
`G`-good neighbourhood, Beuzart-Plessis, Astérisque 418, p. 63).  For `x` semisimple there is an
open `S ∋ x` of `A`, stable under conjugation by the units commuting with `x`, such that
`η_x^G(y) ≠ 0` for every unit `y ∈ S` commuting with `x` with `Ad y` preserving `𝔤`.

`S` is the set of `exists_isOpen_centralizer_le` (where `Z_A(y) ⊆ Z_A(x)`).  Write
`A = ker D ⊕ range D`, `D = ad x` (semisimple), and `Y = Y₀ + Y₁` accordingly.  If
`Y − y Y y⁻¹ ∈ 𝔤_x`, then `T Y = y Y − Y y ∈ ker D`; `T` commutes with `D` and preserves
`ker D`, so `T Y₁ ∈ ker D ∩ range D = 0`, i.e. `Y₁` commutes with `y`, hence with `x`, so
`Y₁ ∈ ker D ∩ range D = 0`. -/
theorem exists_isOpen_descentJac_ne_zero (𝔤 : LieSubalgebra F A) {x : Aˣ}
    (hs : IsSS F (x : A)) :
    ∃ S : Set A, IsOpen S ∧ (x : A) ∈ S ∧
      (∀ y ∈ S, ∀ g gi : A, gi * g = 1 → g * gi = 1 → Commute g x → g * y * gi ∈ S) ∧
      ∀ y : Aˣ, (y : A) ∈ S → Commute (y : A) x →
        (∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) → descentJac 𝔤 x y ≠ 0 := by
  obtain ⟨S, hSo, hxS, hconj, -, hmain⟩ := exists_isOpen_centralizer_le (𝕜 := F) hs
  refine ⟨S, hSo, hxS, hconj, fun y hyS hyx h => ?_⟩
  rw [descentJac_ne_zero_iff h hyx]
  intro Y _ hZ
  set s : A := (x : A)
  set D : Module.End F A := LinearMap.mulLeft F s - LinearMap.mulRight F s with hD
  have hDss : D.IsSemisimple :=
    Module.End.IsSemisimple.sub_of_commute (LinearMap.commute_mulLeft_right s s) hs
      (isSemisimple_mulRight_of_mulLeft hs)
  have hcompl : IsCompl (LinearMap.ker D) (LinearMap.range D) :=
    isCompl_ker_range_of_isSemisimple hDss
  have hDapp : ∀ X, D X = s * X - X * s := fun X => rfl
  have hker : ∀ X, X ∈ LinearMap.ker D ↔ s * X = X * s := fun X => by
    rw [LinearMap.mem_ker, hDapp, sub_eq_zero]
  have hys : Commute (y : A) s := hyx
  -- the Sylvester operator `T X = y X − X y`
  have hT0 : ∀ X, s * X = X * s → s * ((y : A) * X - X * y) = ((y : A) * X - X * y) * s := by
    intro X hX
    have := ad_sylvester_comm (y := (y : A)) (z := (y : A)) hys hys X
    rw [hX, sub_self, mul_zero, zero_mul, sub_zero] at this
    exact sub_eq_zero.mp this
  have hT1 : ∀ X ∈ LinearMap.range D, (y : A) * X - X * y ∈ LinearMap.range D := by
    rintro X ⟨W, rfl⟩
    refine ⟨(y : A) * W - W * y, ?_⟩
    rw [hDapp, hDapp]
    exact ad_sylvester_comm hys hys W
  -- `T Y ∈ ker D`
  have hTY : s * ((y : A) * Y - Y * y) = ((y : A) * Y - Y * y) * s := by
    have e : (y : A) * Y - Y * y = -((Y - (y : A) * Y * ((y⁻¹ : Aˣ) : A)) * y) := by
      rw [sub_mul, mul_assoc _ ((y⁻¹ : Aˣ) : A), Units.inv_mul, mul_one, neg_sub]
    rw [e, mul_neg, neg_mul, ← mul_assoc, hZ, mul_assoc, ← hys.eq, ← mul_assoc]
  obtain ⟨Y₀, hY₀, Y₁, hY₁, rfl⟩ :=
    Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : Y ∈ LinearMap.ker D ⊔ _)
  have hY₀' := (hker Y₀).mp hY₀
  have hTY₁ : (y : A) * Y₁ - Y₁ * y = 0 := by
    have hmem : (y : A) * Y₁ - Y₁ * y ∈ LinearMap.ker D ⊓ LinearMap.range D := by
      refine ⟨(hker _).mpr ?_, hT1 Y₁ hY₁⟩
      have e : (y : A) * Y₁ - Y₁ * y =
          ((y : A) * (Y₀ + Y₁) - (Y₀ + Y₁) * y) - ((y : A) * Y₀ - Y₀ * y) := by noncomm_ring
      rw [e, mul_sub, sub_mul, hTY, hT0 Y₀ hY₀']
    rw [hcompl.inf_eq_bot] at hmem
    exact (Submodule.mem_bot F).mp hmem
  have hY₁x : Commute Y₁ s := hmain (y : A) hyS hys Y₁ (sub_eq_zero.mp hTY₁).symm
  have hY₁0 : Y₁ = 0 := by
    have hmem : Y₁ ∈ LinearMap.ker D ⊓ LinearMap.range D := ⟨(hker _).mpr hY₁x.eq.symm, hY₁⟩
    rw [hcompl.inf_eq_bot] at hmem
    exact (Submodule.mem_bot F).mp hmem
  rw [hY₁0, add_zero]
  exact hY₀'

/-- **`η_x^G(x) ≠ 0` for `x` semisimple**: `1 − Ad x` is injective on `𝔤/𝔤_x`. -/
theorem descentJac_self_ne_zero {𝔤 : LieSubalgebra F A} {x : Aˣ} (hs : IsSS F (x : A))
    (h : ∀ X ∈ 𝔤.toSubmodule, conjAd F x X ∈ 𝔤.toSubmodule) : descentJac 𝔤 x x ≠ 0 := by
  obtain ⟨S, -, hxS, -, hS⟩ := exists_isOpen_descentJac_ne_zero 𝔤 hs
  exact hS x hxS (Commute.refl _) h

/-- **A `G`-good domain at `x`** (Beuzart-Plessis, Astérisque 418, §3.2, p. 63, the definition
after (3.2.3) and its three-condition criterion): a subset `Ω` of `Z_G(x)(F)`, open and closed in
`Z_G(x)(F)` and invariant under conjugation by `Z_G(x)(F)`, with `η_x^G(y) ≠ 0` for `y ∈ Ω`
(`descentJac`) and such that `g Ω g⁻¹ ∩ Ω ≠ ∅` only for `g ∈ Z_G(x)(F)`.  Together with the
invariance, the last clause is BP's "`g⁻¹ Ω_x g ∩ Ω_x` is nonempty if and only if
`g ∈ Z_G(x)(F)`" for nonempty `Ω`.  BP asks `Ω` to be open and completely `Z_G(x)(F)`-invariant;
here it is open, closed and invariant, which implies completely invariant (BP §1.7, p. 31:
"Closed invariant subsets are automatically completely invariant").  This closed form is the
non-archimedean one, hence the `IsUltrametricDist` binder: over `ℝ` or `ℂ` a nonempty open and
closed subset of a connected `Z_G(x)(F)` contains `1`, where `η_x^G` vanishes for non-central
`x`. -/
structure IsGoodDomain [IsUltrametricDist F] (G : Subgroup Aˣ) (𝔤 : LieSubalgebra F A)
    (x : ↥G) (Ω : Set ↥G) :
    Prop where
  commute : ∀ y ∈ Ω, y * x = x * y
  isOpen : IsOpen (Subtype.val ⁻¹' Ω : Set ↥(Subgroup.centralizer {x}))
  isClosed : IsClosed (Subtype.val ⁻¹' Ω : Set ↥(Subgroup.centralizer {x}))
  conj_mem : ∀ g : ↥G, g * x = x * g → ∀ y ∈ Ω, g * y * g⁻¹ ∈ Ω
  descentJac_ne_zero : ∀ y ∈ Ω, descentJac 𝔤 (x : Aˣ) (y : Aˣ) ≠ 0
  commute_of_conj_mem : ∀ g : ↥G, ∀ y ∈ Ω, g * y * g⁻¹ ∈ Ω → g * x = x * g

omit [FiniteDimensional F A] [IsModuleTopology F A] in
/-- An invariant subset of a good domain that is open and closed in `Z_G(x)(F)` is a good
domain (rigidity and `η ≠ 0` pass to subsets). -/
theorem IsGoodDomain.mono [IsUltrametricDist F] {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {x : ↥G} {Ω Ω' : Set ↥G}
    (hΩ : IsGoodDomain G 𝔤 x Ω) (hsub : Ω' ⊆ Ω)
    (ho : IsOpen (Subtype.val ⁻¹' Ω' : Set ↥(Subgroup.centralizer {x})))
    (hc : IsClosed (Subtype.val ⁻¹' Ω' : Set ↥(Subgroup.centralizer {x})))
    (hinv : ∀ g : ↥G, g * x = x * g → ∀ y ∈ Ω', g * y * g⁻¹ ∈ Ω') :
    IsGoodDomain G 𝔤 x Ω' where
  commute y hy := hΩ.commute y (hsub hy)
  isOpen := ho
  isClosed := hc
  conj_mem := hinv
  descentJac_ne_zero y hy := hΩ.descentJac_ne_zero y (hsub hy)
  commute_of_conj_mem g y hy hgy := hΩ.commute_of_conj_mem g y (hsub hy) (hsub hgy)

end Jacobian

end GSpinGGP
