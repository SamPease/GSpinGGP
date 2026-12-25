/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.DescentJacobianRestrict
import GSpinGGP.Foundations.Determinant
import GSpinGGP.Foundations.ExpLocal

/-!
# Invariance and local constancy of `descentJac`, and locally constant multipliers

General properties of `descentJac 𝔤 x y = |det(1 − Ad y)|_{𝔤/𝔤_x}|_F`
(Beuzart-Plessis, Astérisque 418, §3.2, (3.2.4), p. 63), together with multiplying local germ
expansions by locally constant functions:

* `descentJac_central_mul`: `η_x^𝔤(c y) = η_x^𝔤(y)` for central units `c`;
* `descentJac_conj`: `η_x^𝔤(g y g⁻¹) = η_x^𝔤(y)` for units `g` commuting with `x` and normalizing
  `𝔤`;
* `eventually_descentJac_eq_of_ne_zero`: over an ultrametric local field, `y ↦ η_x^𝔤(y)` is locally
  constant on `Z_G(x)(F)` at every point where `η_x^𝔤(y) ≠ 0`;
* `HasGermExpansion.mul_of_eventually_eq`: multiplying a local expansion by a locally constant
  function scales the germ coefficients by the value at the basepoint.
-/

noncomputable section

open Filter Topology Module

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

/-! ## 1. Invariance and local constancy of `descentJac` -/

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

/-- **`η_x^𝔤(g y g⁻¹) = η_x^𝔤(y)`** for any unit `g` commuting with `x` whose adjoint action
preserves `𝔤`: `Ad g` induces a linear automorphism of `𝔤/𝔤_x` conjugating `1 − Ad y` to
`1 − Ad(g y g⁻¹)`. -/
theorem descentJac_conj (𝔤 : LieSubalgebra F A) {x g : Aˣ}
    (hg : ∀ X ∈ 𝔤.toSubmodule, conjAd F g X ∈ 𝔤.toSubmodule)
    (hgi : ∀ X ∈ 𝔤.toSubmodule, conjAd F g⁻¹ X ∈ 𝔤.toSubmodule)
    (hgx : Commute (g : A) x) (y : Aˣ) :
    descentJac 𝔤 x (g * y * g⁻¹) = descentJac 𝔤 x y := by
  -- Step 1: conjugation identities and equivalence of the two `dite` side conditions
  have hconj : ∀ (u v : Aˣ) (X : A), conjAd F (u * v) X = conjAd F u (conjAd F v X) :=
    fun u v X => by
      simp only [conjAd_apply, mul_inv_rev, Units.val_mul, mul_assoc]
  have hinv : ∀ X : A, conjAd F g (conjAd F g⁻¹ X) = X := fun X => by
    rw [← hconj, mul_inv_cancel]; simp [conjAd_apply]
  have hinv' : ∀ X : A, conjAd F g⁻¹ (conjAd F g X) = X := fun X => by
    rw [← hconj, inv_mul_cancel]; simp [conjAd_apply]
  have hcomm : Commute ((g * y * g⁻¹ : Aˣ) : A) x ↔ Commute (y : A) x := by
    have hgi_x : Commute ((g⁻¹ : Aˣ) : A) x := hgx.units_inv_left
    constructor
    · intro h
      have e : (y : A) = ((g⁻¹ : Aˣ) : A) * ((g * y * g⁻¹ : Aˣ) : A) * (g : A) := by
        simp [mul_assoc]
      rw [e]
      exact (hgi_x.mul_left h).mul_left hgx
    · intro h
      rw [Units.val_mul, Units.val_mul]
      exact (hgx.mul_left h).mul_left hgi_x
  have hst : (∀ X ∈ 𝔤.toSubmodule, conjAd F (g * y * g⁻¹) X ∈ 𝔤.toSubmodule) ↔
      (∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) := by
    constructor
    · intro h X hX
      have := hgi _ (h _ (hg X hX))
      rwa [hconj, hconj, hinv', hinv'] at this
    · intro h X hX
      rw [hconj, hconj]
      exact hg _ (h _ (hgi X hX))
  unfold descentJac
  by_cases h : (∀ X ∈ 𝔤.toSubmodule, conjAd F y X ∈ 𝔤.toSubmodule) ∧ Commute (y : A) x
  · have h' : (∀ X ∈ 𝔤.toSubmodule, conjAd F (g * y * g⁻¹) X ∈ 𝔤.toSubmodule) ∧
        Commute ((g * y * g⁻¹ : Aˣ) : A) x := ⟨hst.mpr h.1, hcomm.mpr h.2⟩
    rw [dite_eq_left h', dite_eq_left h]
    congr 1
    -- Step 2: `Ad g` induces an automorphism `eQ` of `𝔤/𝔤_x` conjugating `1 − Ad y`
    set N := lieCentralizerIn 𝔤 (x : A)
    let fG : 𝔤.toSubmodule →ₗ[F] 𝔤.toSubmodule := (conjAd F g).toLinearEquiv.toLinearMap.restrict hg
    let fGi : 𝔤.toSubmodule →ₗ[F] 𝔤.toSubmodule :=
      (conjAd F g⁻¹).toLinearEquiv.toLinearMap.restrict hgi
    have hN : ∀ (u : Aˣ) (hu : ∀ X ∈ 𝔤.toSubmodule, conjAd F u X ∈ 𝔤.toSubmodule),
        Commute (u : A) x →
        N ≤ N.comap ((conjAd F u).toLinearEquiv.toLinearMap.restrict hu) := by
      intro u hu hux X hX
      rw [Submodule.mem_comap, mem_lieCentralizerIn]
      rw [mem_lieCentralizerIn] at hX
      change (x : A) * ((u : A) * X * ((u⁻¹ : Aˣ) : A)) =
        ((u : A) * X * ((u⁻¹ : Aˣ) : A)) * x
      exact ((hux.symm.mul_right (show Commute (x : A) X from hX)).mul_right
        hux.units_inv_left.symm).eq
    let qG : (𝔤.toSubmodule ⧸ N) →ₗ[F] (𝔤.toSubmodule ⧸ N) := N.mapQ N fG (hN g hg hgx)
    let qGi : (𝔤.toSubmodule ⧸ N) →ₗ[F] (𝔤.toSubmodule ⧸ N) :=
      N.mapQ N fGi (hN g⁻¹ hgi hgx.units_inv_left)
    let eQ : (𝔤.toSubmodule ⧸ N) ≃ₗ[F] (𝔤.toSubmodule ⧸ N) :=
      LinearEquiv.ofLinearMap qG qGi
        (by
          apply Submodule.linearMap_qext N
          ext X
          change Submodule.Quotient.mk (fG (fGi X)) = Submodule.Quotient.mk X
          congr 1; exact Subtype.ext (hinv X))
        (by
          apply Submodule.linearMap_qext N
          ext X
          change Submodule.Quotient.mk (fGi (fG X)) = Submodule.Quotient.mk X
          congr 1; exact Subtype.ext (hinv' X))
    have hEq : N.mapQ N (oneSubConjOn 𝔤 (g * y * g⁻¹) h'.1) (le_comap_oneSubConjOn h'.1 h'.2) =
        eQ.conj (N.mapQ N (oneSubConjOn 𝔤 y h.1) (le_comap_oneSubConjOn h.1 h.2)) := by
      apply Submodule.linearMap_qext N
      ext X
      change Submodule.Quotient.mk (oneSubConjOn 𝔤 (g * y * g⁻¹) h'.1 X) =
        Submodule.Quotient.mk (fG (oneSubConjOn 𝔤 y h.1 (fGi X)))
      congr 1
      apply Subtype.ext
      change (X : A) - conjAd F (g * y * g⁻¹) X =
        conjAd F g ((conjAd F g⁻¹ X : A) - conjAd F y (conjAd F g⁻¹ X))
      rw [map_sub, hinv, hconj, hconj]
    rw [hEq, LinearMap.det_conj']
  · have h' : ¬ ((∀ X ∈ 𝔤.toSubmodule, conjAd F (g * y * g⁻¹) X ∈ 𝔤.toSubmodule) ∧
        Commute ((g * y * g⁻¹ : Aˣ) : A) x) := fun ⟨h1, h2⟩ => h ⟨hst.mp h1, hcomm.mp h2⟩
    rw [dite_eq_right h', dite_eq_right h]

/-- **Local constancy of `descentJac` on `Z_G(x)(F)` where `η_x^𝔤 ≠ 0`** (`F` ultrametric):
`z ↦ det(1 − Ad z)|_{𝔤/𝔤_x}` is continuous into `F`, and spheres around `0` are open in an
ultrametric field (`IsUltrametricDist.isOpen_sphere`), so `|det(1 − Ad z)|_F` is constant near
every point where it is nonzero (`absF_eq_of_norm_eq`). -/
theorem eventually_descentJac_eq_of_ne_zero [IsUltrametricDist F] [FiniteDimensional F A]
    [TopologicalSpace A] [IsModuleTopology F A] {G : Subgroup Aˣ} (𝔤 : LieSubalgebra F A)
    (hG : ∀ g ∈ G, ∀ X ∈ 𝔤.toSubmodule, conjAd F g X ∈ 𝔤.toSubmodule) {x : ↥G}
    {y : ↥(Subgroup.centralizer ({x} : Set ↥G))}
    (hη : descentJac 𝔤 (x : Aˣ) ((y : ↥G) : Aˣ) ≠ 0) :
    ∀ᶠ z : ↥(Subgroup.centralizer ({x} : Set ↥G)) in 𝓝 y,
      descentJac 𝔤 (x : Aˣ) ((z : ↥G) : Aˣ) = descentJac 𝔤 (x : Aˣ) ((y : ↥G) : Aˣ) := by
  -- Step 1: express `η_x^𝔤(z)` as `|det(op z)|_F` on the finite-dimensional quotient `Q = 𝔤/𝔤_x`
  have := isTopologicalRing_of_moduleTopology F A
  set N := lieCentralizerIn 𝔤 ((x : Aˣ) : A)
  set Q := 𝔤.toSubmodule ⧸ N
  have hst : ∀ z : ↥(Subgroup.centralizer ({x} : Set ↥G)),
      ∀ X ∈ 𝔤.toSubmodule, conjAd F ((z : ↥G) : Aˣ) X ∈ 𝔤.toSubmodule :=
    fun z => hG ((z : ↥G) : Aˣ) (z : ↥G).property
  have hcx : ∀ z : ↥(Subgroup.centralizer ({x} : Set ↥G)),
      Commute (((z : ↥G) : Aˣ) : A) ((x : Aˣ) : A) := fun z =>
    congrArg (fun g : ↥G => ((g : Aˣ) : A)) (Subgroup.mem_centralizer_singleton_iff.mp z.property)
  let op : ↥(Subgroup.centralizer ({x} : Set ↥G)) → Module.End F Q := fun z =>
    N.mapQ N (oneSubConjOn 𝔤 ((z : ↥G) : Aˣ) (hst z)) (le_comap_oneSubConjOn (hst z) (hcx z))
  have hdet_eq : ∀ z : ↥(Subgroup.centralizer ({x} : Set ↥G)),
      descentJac 𝔤 (x : Aˣ) ((z : ↥G) : Aˣ) = absF (LinearMap.det (op z)) := fun z => by
    unfold descentJac
    rw [dite_eq_left ⟨hst z, hcx z⟩]
  -- Step 2: `z ↦ det(op z)` is continuous into `F`, and spheres around `0` are open (ultrametric)
  let b := Module.finBasis F Q
  have hcont_det : Continuous (fun z : ↥(Subgroup.centralizer ({x} : Set ↥G)) =>
      LinearMap.det (op z)) := by
    refine continuous_det_of_continuous_repr b op fun v i => ?_
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective N v
    let φ : 𝔤.toSubmodule →ₗ[F] F := (b.coord i).comp N.mkQ
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
    have hψc : Continuous ψ := IsModuleTopology.continuous_of_linearMap ψ
    have hfun : (fun z : ↥(Subgroup.centralizer ({x} : Set ↥G)) =>
        b.repr (op z (Submodule.Quotient.mk w)) i) =
        fun z : ↥(Subgroup.centralizer ({x} : Set ↥G)) =>
          ψ ((w : A) - (((z : ↥G) : Aˣ) : A) * (w : A) * ((((z : ↥G) : Aˣ)⁻¹ : Aˣ) : A)) := by
      funext z
      change φ (oneSubConjOn 𝔤 ((z : ↥G) : Aˣ) (hst z) w) = _
      exact (LinearMap.congr_fun hψ (oneSubConjOn 𝔤 ((z : ↥G) : Aˣ) (hst z) w)).symm
    rw [hfun]
    have hzc : Continuous (fun z : ↥(Subgroup.centralizer ({x} : Set ↥G)) =>
        ((z : ↥G) : Aˣ)) := continuous_subtypeVal.comp continuous_subtypeVal
    exact hψc.comp (continuous_const.sub
      (((Units.continuous_val.comp hzc).mul continuous_const).mul
        (Units.continuous_val.comp (continuous_inv.comp hzc))))
  have hdy : LinearMap.det (op y) ≠ 0 := by
    intro h0
    rw [hdet_eq y, h0, absF_zero] at hη
    exact hη rfl
  have hopen : IsOpen (Metric.sphere (0 : F) ‖LinearMap.det (op y)‖) :=
    IsUltrametricDist.isOpen_sphere (0 : F) (norm_pos_iff.mpr hdy).ne'
  have hmem : (fun z => LinearMap.det (op z)) ⁻¹'
      Metric.sphere (0 : F) ‖LinearMap.det (op y)‖ ∈ 𝓝 y :=
    (hopen.preimage hcont_det).mem_nhds (by simp)
  filter_upwards [hmem] with z hz
  rw [hdet_eq z, hdet_eq y]
  exact absF_eq_of_norm_eq hdy (by simpa using hz)

end DescentJacProps

/-! ## 2. Locally constant multipliers on local expansions -/

section LocallyConstantMul

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {A : Type*} [Ring A] [Algebra F A] [TopologicalSpace A] [Module.Finite F A] [IsModuleTopology F A]

/-- Multiplying a function with a local expansion at `x` by a function locally constant at `x`
scales the germ coefficients by `κ x`. -/
theorem HasGermExpansion.mul_of_eventually_eq {G : Subgroup Aˣ} {𝔤 : LieSubalgebra F A}
    {b : LinearMap.BilinForm F A} {ψ : NontrivialAddChar F} {κ θ : ↥G → ℂ} {x : ↥G}
    (hκ : ∀ᶠ y in 𝓝 x, κ y = κ x)
    {c : NilOrbit (grpCentralizer G (x : Aˣ)) (lieCentralizer 𝔤 ((x : Aˣ) : A)) → ℂ}
    (hc : HasGermExpansion G 𝔤 b ψ θ x c) :
    HasGermExpansion G 𝔤 b ψ (fun g => κ g * θ g) x (fun O => κ x * c O) := by
  obtain ⟨hfin, ω, hω, hexp⟩ := hc
  obtain ⟨U, hU, hUκ⟩ := hκ.exists_mem
  refine ⟨hfin.subset fun O hO => fun h => hO (by simp [h]),
    ω ∩ {X | ∀ y : ↥G, ((y : Aˣ) : A) = ((x : Aˣ) : A) * expA F X → y ∈ U},
    inter_mem hω (eventually_mul_expA_mem F hU), fun X hX hXc hXr y hy => ?_⟩
  dsimp only
  rw [hUκ y (hX.2 y hy), hexp X hX.1 hXc hXr y hy, mul_finsum]
  simp only [mul_assoc]

end LocallyConstantMul

end GSpinGGP
