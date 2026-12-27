/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.DescentJacobianRestrict
import GSpinGGP.Foundations.Determinant
import GSpinGGP.Foundations.TorusIntegrability

/-!
# Invariance and local constancy of `descentJac`

General properties of `descentJac 𝔤 x y = |det(1 − Ad y)|_{𝔤/𝔤_x}|_F`
(Beuzart-Plessis, Astérisque 418, §3.2, (3.2.4), p. 63):

* `descentJac_central_mul`: `η_x^𝔤(c y) = η_x^𝔤(y)` for central units `c`;
* `descentJac_conj`: `η_x^𝔤(g y g⁻¹) = η_x^𝔤(y)` for units `g` commuting with `x` and normalizing
  `𝔤`; more generally for `g` with `g x g⁻¹ = c x`, `c` central (`descentJac_conj_of_conj_eq`);
* `continuous_descentJac`: over an ultrametric local field, `y ↦ η_x^𝔤(y)` is continuous on the
  elements that commute with `x` and preserve `𝔤`;
* `eventually_descentJac_eq_of_ne_zero`: over an ultrametric local field, `y ↦ η_x^𝔤(y)` is locally
  constant on `Z_G(x)(F)` at every point where `η_x^𝔤(y) ≠ 0`.
-/

noncomputable section

open Filter Topology Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

section DescentJacProps

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] {A : Type*} [Ring A]
  [Algebra F A]

/-- **`η_x^𝔤(c y) = η_x^𝔤(y)` for a central unit `c`** (`Ad(c y) = Ad y`). -/
theorem descentJac_central_mul (𝔤 : LieSubalgebra F A) {c : Aˣ}
    (hc : ∀ a : A, (c : A) * a = a * c) (x y : Aˣ) :
    descentJac 𝔤 x (c * y) = descentJac 𝔤 x y := by
  have hAd : ∀ X, conjAd F (c * y) X = conjAd F y X := fun X =>
    congrArg (fun f => f X) (conjAd_central_mul (F := F) c y hc)
  have hcomm : Commute ((c * y : Aˣ) : A) x ↔ Commute (y : A) x := by
    constructor
    · intro h
      have : (y : A) = ((c⁻¹ : Aˣ) : A) * ((c * y : Aˣ) : A) := by
        rw [Units.val_mul, ← mul_assoc, Units.inv_mul, one_mul]
      rw [this]
      exact Commute.mul_left (Commute.units_inv_left (show Commute (c : A) x from hc x)) h
    · intro h
      rw [Units.val_mul]
      exact Commute.mul_left (hc x) h
  have hst : (∀ X ∈ 𝔤.toSubmodule, conjAd F (c * y) X ∈ 𝔤.toSubmodule) ↔
      (∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) :=
    forall₂_congr fun X _ => by rw [hAd X]
  unfold descentJac
  by_cases h : (∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) ∧ Commute (y : A) x
  · have h' : (∀ X ∈ 𝔤.toSubmodule, conjAd F (c * y) X ∈ 𝔤.toSubmodule) ∧
        Commute ((c * y : Aˣ) : A) x := ⟨hst.mpr h.1, hcomm.mpr h.2⟩
    rw [dite_eq_left h', dite_eq_left h]
    congr 2
    apply Submodule.linearMap_qext
    ext X
    change Submodule.Quotient.mk (oneSubConjOn 𝔤 (c * y) h'.1 X) =
      Submodule.Quotient.mk (oneSubConjOn 𝔤 y h.1 X)
    congr 1
    apply Subtype.ext
    change (X : A) - conjAd F (c * y) X = (X : A) - conjAd F y X
    rw [hAd]
  · have h' : ¬ ((∀ X ∈ 𝔤.toSubmodule, conjAd F (c * y) X ∈ 𝔤.toSubmodule) ∧
        Commute ((c * y : Aˣ) : A) x) := fun ⟨h1, h2⟩ => h ⟨hst.mp h1, hcomm.mp h2⟩
    rw [dite_eq_right h', dite_eq_right h]

/-- **`η_x^𝔤(g y g⁻¹) = η_x^𝔤(y)`** for a unit `g` whose adjoint action preserves `𝔤` and the
centralizer of `x` (`hgx`): `Ad g` induces a linear automorphism of `𝔤/𝔤_x` conjugating `1 − Ad y`
to `1 − Ad(g y g⁻¹)`. -/
private theorem descentJac_conj_of_commute_iff (𝔤 : LieSubalgebra F A) {x g : Aˣ}
    (hg : ∀ X ∈ 𝔤.toSubmodule, conjAd F g X ∈ 𝔤.toSubmodule)
    (hgi : ∀ X ∈ 𝔤.toSubmodule, conjAd F g⁻¹ X ∈ 𝔤.toSubmodule)
    (hgx : ∀ X : A, Commute (conjAd F g X) x ↔ Commute X x) (y : Aˣ) :
    descentJac 𝔤 x (g * y * g⁻¹) = descentJac 𝔤 x y := by
  have hconj : ∀ (u v : Aˣ) (X : A), conjAd F (u * v) X = conjAd F u (conjAd F v X) :=
    fun u v X => by simp only [conjAd_apply, mul_inv_rev, Units.val_mul, mul_assoc]
  have hinv : ∀ X : A, conjAd F g (conjAd F g⁻¹ X) = X := fun X => by
    rw [← hconj, mul_inv_cancel]; simp [conjAd_apply]
  have hinv' : ∀ X : A, conjAd F g⁻¹ (conjAd F g X) = X := fun X => by
    rw [← hconj, inv_mul_cancel]; simp [conjAd_apply]
  have hcomm : Commute ((g * y * g⁻¹ : Aˣ) : A) x ↔ Commute (y : A) x := by
    rw [← hgx y, conjAd_apply, Units.val_mul, Units.val_mul]
  have hst : (∀ X ∈ 𝔤.toSubmodule, conjAd F (g * y * g⁻¹) X ∈ 𝔤.toSubmodule) ↔
      ∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule := by
    refine ⟨fun h X hX => ?_, fun h X hX => ?_⟩
    · simpa only [hconj, hinv'] using hgi _ (h _ (hg X hX))
    · simpa only [hconj] using hg _ (h _ (hgi X hX))
  unfold descentJac
  by_cases h : (∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) ∧ Commute (y : A) x
  · have h' := And.intro (hst.mpr h.1) (hcomm.mpr h.2)
    rw [dite_eq_left h', dite_eq_left h]
    congr 1
    let e : 𝔤.toSubmodule ≃ₗ[F] 𝔤.toSubmodule :=
      LinearEquiv.ofLinearMap ((conjAd F g).toLinearEquiv.toLinearMap.restrict hg)
        ((conjAd F g⁻¹).toLinearEquiv.toLinearMap.restrict hgi)
        (LinearMap.ext fun X => Subtype.ext (hinv X))
        (LinearMap.ext fun X => Subtype.ext (hinv' X))
    have he : (lieCentralizerIn 𝔤 (x : A)).map (e : 𝔤.toSubmodule →ₗ[F] 𝔤.toSubmodule) =
        lieCentralizerIn 𝔤 (x : A) := by
      ext X
      rw [Submodule.mem_map_equiv, mem_lieCentralizerIn, mem_lieCentralizerIn]
      have h1 := hgx (conjAd F g⁻¹ X)
      rw [hinv] at h1
      exact ⟨fun h => (h1.2 (Commute.symm h)).symm, fun h => (h1.1 (Commute.symm h)).symm⟩
    have hEq : (lieCentralizerIn 𝔤 (x : A)).mapQ (lieCentralizerIn 𝔤 (x : A))
          (oneSubConjOn 𝔤 (g * y * g⁻¹) h'.1) (le_comap_oneSubConjOn h'.1 h'.2) =
        (Submodule.Quotient.equiv _ _ e he).conj ((lieCentralizerIn 𝔤 (x : A)).mapQ _
          (oneSubConjOn 𝔤 y h.1) (le_comap_oneSubConjOn h.1 h.2)) := by
      apply Submodule.linearMap_qext
      ext X
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk (e (oneSubConjOn 𝔤 y h.1 (e.symm X)))
      congr 1
      apply Subtype.ext
      change (X : A) - conjAd F (g * y * g⁻¹) X =
        conjAd F g ((conjAd F g⁻¹ X : A) - conjAd F y (conjAd F g⁻¹ X))
      rw [map_sub, hinv, hconj, hconj]
    rw [hEq, LinearMap.det_conj']
  · have h' := mt (And.imp hst.mp hcomm.mp) h
    rw [dite_eq_right h', dite_eq_right h]

/-- **`η_x^𝔤(g y g⁻¹) = η_x^𝔤(y)` for `g x g⁻¹ = c x` with `c` central**: `g` normalizes the
centralizer of `x`. -/
theorem descentJac_conj_of_conj_eq (𝔤 : LieSubalgebra F A) {x g c : Aˣ}
    (hg : ∀ X ∈ 𝔤.toSubmodule, conjAd F g X ∈ 𝔤.toSubmodule)
    (hgi : ∀ X ∈ 𝔤.toSubmodule, conjAd F g⁻¹ X ∈ 𝔤.toSubmodule)
    (hc : ∀ a : A, (c : A) * a = a * c) (hgx : g * x * g⁻¹ = c * x) (y : Aˣ) :
    descentJac 𝔤 x (g * y * g⁻¹) = descentJac 𝔤 x y := by
  refine descentJac_conj_of_commute_iff 𝔤 hg hgi (fun X => ?_) y
  have h1 : Commute (conjAd F g X) ((g * x * g⁻¹ : Aˣ) : A) ↔ Commute X x := by
    rw [Units.val_mul, Units.val_mul, commute_units_conj_iff, conjAd_apply]
    simp [mul_assoc]
  rw [← h1, hgx, Units.val_mul]
  have hcX : Commute (conjAd F g X) (c : A) := (hc _).symm
  refine ⟨fun h => hcX.mul_right h, fun h => ?_⟩
  have := hcX.units_inv_right.mul_right h
  rwa [Units.inv_mul_cancel_left] at this

/-- **`η_x^𝔤(g y g⁻¹) = η_x^𝔤(y)`** for a unit `g` commuting with `x` whose adjoint action
preserves `𝔤`. -/
theorem descentJac_conj (𝔤 : LieSubalgebra F A) {x g : Aˣ}
    (hg : ∀ X ∈ 𝔤.toSubmodule, conjAd F g X ∈ 𝔤.toSubmodule)
    (hgi : ∀ X ∈ 𝔤.toSubmodule, conjAd F g⁻¹ X ∈ 𝔤.toSubmodule)
    (hgx : Commute (g : A) x) (y : Aˣ) :
    descentJac 𝔤 x (g * y * g⁻¹) = descentJac 𝔤 x y :=
  descentJac_conj_of_conj_eq 𝔤 hg hgi (c := 1) (fun a => by simp) (by
    rw [one_mul, (Units.ext hgx.eq : g * x = x * g), mul_inv_cancel_right]) y

/-- **`η_x^𝔤` is the absolute value of a continuous function** `y ↦ det(1 − Ad y)|_{𝔤/𝔤_x}` on the
units `y` commuting with `x` whose adjoint action preserves `𝔤`. -/
theorem exists_continuous_descentJac_eq [FiniteDimensional F A] [TopologicalSpace A]
    [IsModuleTopology F A] (𝔤 : LieSubalgebra F A) (x : Aˣ) :
    ∃ δ : {y : Aˣ // (∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) ∧ Commute (y : A) x} → F,
      Continuous δ ∧ ∀ y, descentJac 𝔤 x y.1 = absF (δ y) := by
  have := isTopologicalRing_of_moduleTopology F A
  set N := lieCentralizerIn 𝔤 (x : A)
  let op := fun z : {y : Aˣ // (∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) ∧
      Commute (y : A) x} =>
    N.mapQ N (oneSubConjOn 𝔤 z.1 z.2.1) (le_comap_oneSubConjOn z.2.1 z.2.2)
  refine ⟨fun z => LinearMap.det (op z), ?_, fun z => ?_⟩
  · let b := Module.finBasis F (𝔤.toSubmodule ⧸ N)
    refine continuous_det_of_continuous_repr b op fun v i => ?_
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective N v
    let φ : 𝔤.toSubmodule →ₗ[F] F := (b.coord i).comp N.mkQ
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
    have hψc : Continuous ψ := IsModuleTopology.continuous_of_linearMap ψ
    have hfun : (fun z => b.repr (op z (Submodule.Quotient.mk w)) i) =
        fun z => ψ ((w : A) - (z.1 : A) * (w : A) * ((z.1⁻¹ : Aˣ) : A)) := by
      funext z
      change φ (oneSubConjOn 𝔤 z.1 z.2.1 w) = _
      exact (LinearMap.congr_fun hψ (oneSubConjOn 𝔤 z.1 z.2.1 w)).symm
    rw [hfun]
    exact hψc.comp (continuous_const.sub
      (((Units.continuous_val.comp continuous_subtypeVal).mul continuous_const).mul
        (Units.continuous_val.comp (continuous_inv.comp continuous_subtypeVal))))
  · unfold descentJac
    rw [dite_eq_left z.2]

/-- `t ↦ |det(1 − Ad (u t))|_{𝔤/𝔤_x}|` is continuous for a continuous family `u` of elements that
commute with `x` and preserve `𝔤`. -/
theorem continuous_descentJac [IsUltrametricDist F] [FiniteDimensional F A] [TopologicalSpace A]
    [IsModuleTopology F A] {T : Type*} [TopologicalSpace T] (𝔤 : LieSubalgebra F A) {x : Aˣ}
    {u : T → Aˣ} (hu : Continuous u)
    (hAd : ∀ t, ∀ X ∈ 𝔤.toSubmodule, conjAd F (u t) X ∈ 𝔤.toSubmodule)
    (hux : ∀ t, Commute (u t : A) x) : Continuous fun t => descentJac 𝔤 x (u t) := by
  obtain ⟨δ, hδ, hJ⟩ := exists_continuous_descentJac_eq 𝔤 x
  refine ((continuous_absF.comp hδ).comp (hu.subtype_mk fun t => ⟨hAd t, hux t⟩)).congr fun t => ?_
  exact (hJ ⟨u t, hAd t, hux t⟩).symm

/-- **Local constancy of `descentJac` on `Z_G(x)(F)` where `η_x^𝔤 ≠ 0`** (`F` ultrametric):
`z ↦ det(1 − Ad z)|_{𝔤/𝔤_x}` is continuous into `F` (`exists_continuous_descentJac_eq`), and spheres
around `0` are open in an ultrametric field (`IsUltrametricDist.isOpen_sphere`), so
`|det(1 − Ad z)|_F` is constant near every point where it is nonzero (`absF_eq_of_norm_eq`). -/
theorem eventually_descentJac_eq_of_ne_zero [IsUltrametricDist F] [FiniteDimensional F A]
    [TopologicalSpace A] [IsModuleTopology F A] {G : Subgroup Aˣ} (𝔤 : LieSubalgebra F A)
    (hG : ∀ g ∈ G, ∀ X ∈ 𝔤.toSubmodule, conjAd F g X ∈ 𝔤.toSubmodule) {x : ↥G}
    {y : ↥(Subgroup.centralizer ({x} : Set ↥G))}
    (hη : descentJac 𝔤 (x : Aˣ) ((y : ↥G) : Aˣ) ≠ 0) :
    ∀ᶠ z : ↥(Subgroup.centralizer ({x} : Set ↥G)) in 𝓝 y,
      descentJac 𝔤 (x : Aˣ) ((z : ↥G) : Aˣ) = descentJac 𝔤 (x : Aˣ) ((y : ↥G) : Aˣ) := by
  obtain ⟨δ, hδ, hJ⟩ := exists_continuous_descentJac_eq 𝔤 (x : Aˣ)
  let e := fun z : ↥(Subgroup.centralizer ({x} : Set ↥G)) =>
    (⟨((z : ↥G) : Aˣ), hG _ (z : ↥G).property, congrArg (fun g : ↥G => ((g : Aˣ) : A))
      (Subgroup.mem_centralizer_singleton_iff.mp z.property)⟩ :
        {y : Aˣ // (∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) ∧ Commute (y : A) (x : Aˣ)})
  have he : Continuous e := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  have hdy : δ (e y) ≠ 0 := fun h0 => hη (by rw [hJ (e y), h0, absF_zero])
  have hopen : IsOpen (Metric.sphere (0 : F) ‖δ (e y)‖) :=
    IsUltrametricDist.isOpen_sphere (0 : F) (norm_pos_iff.mpr hdy).ne'
  have hmem : (δ ∘ e) ⁻¹' Metric.sphere (0 : F) ‖δ (e y)‖ ∈ 𝓝 y :=
    (hopen.preimage (hδ.comp he)).mem_nhds (mem_sphere_zero_iff_norm.2 rfl)
  filter_upwards [hmem] with z hz
  rw [hJ (e z), hJ (e y)]
  exact absF_eq_of_norm_eq hdy (mem_sphere_zero_iff_norm.1 hz)

end DescentJacProps

end GSpinGGP
