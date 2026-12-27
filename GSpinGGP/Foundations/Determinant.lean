/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import TauCeti.LinearAlgebra.Determinant.Quotient
import GSpinGGP.Foundations.CharpolyContinuous

/-!
# Determinants of families of endomorphisms

* `continuous_det_of_continuous_repr`, `continuous_det_restrict_of_continuous`: continuity of
  `x ↦ det (f x)` and `x ↦ det (f x|_C)`;
* `charpoly_eq_mul_of_isCompl`, `trailingCoeff_charpoly_of_det_ne_zero`,
  `trailingCoeff_charpoly_zero`: block-diagonal characteristic polynomials and their trailing
  coefficients;
* `trailingCoeff_charpoly_of_isCompl_of_isNilpotent`, `trailingCoeff_charpoly_of_isCompl`: for
  `E = P ⊕ C` with both summands stable, `f` nilpotent on `P` (for example `P = ker f`) and
  invertible on `C`, the trailing coefficient of the characteristic polynomial of `f` is
  `± det (f|_C)`; for `P = ker f`, `det (f|_C) ≠ 0`;
* `disjoint_ker_range_of_isSemisimple`, `isCompl_ker_range_of_isSemisimple`: `E = ker f ⊕ im f` for
  semisimple `f`;
* `mapsTo_range_of_commute`, `mapsTo_ker_sub_one_of_commute`, `mapsTo_range_sub_one_of_commute`:
  endomorphisms commuting with `A` preserve `im A`, `ker (A − 1)` and `im (A − 1)`;
* `comp_comp_subtype_eq_restrict`, `continuous_det_comp_comp_subtype`: restrictions as
  compressions `π ∘ M ∘ ι` by a projection, and continuity of their determinant;
* `det_eq_det_restrict_mul_det_restrict`: `det M = det(M|_K) det(M|_R)` for `V = K ⊕ R`, both
  stable; `det_restrict_restrict`: restriction to a submodule of a submodule;
* `pow_finrank_eq_one_of_conj_eq_smul`: if `g u g⁻¹ = c • u` for units of a finite-dimensional
  algebra, then `c ^ dim = 1` (by the norm).
-/

open Filter Topology

namespace GSpinGGP

/-- The determinant of a family of endomorphisms whose matrix coefficients in a basis are
continuous is continuous. -/
theorem continuous_det_of_continuous_repr {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] {X : Type*} [TopologicalSpace X] {U : Type*} [AddCommGroup U]
    [Module K U] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K U)
    (f : X → U →ₗ[K] U) (hf : ∀ v i, Continuous fun x => b.repr (f x v) i) :
    Continuous fun x => LinearMap.det (f x) := by
  simp_rw [← LinearMap.det_toMatrix b]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp only [LinearMap.toMatrix_apply]
  exact hf (b j) i

/-- **Characteristic polynomial of a block-diagonal endomorphism**: for `E = P ⊕ R` with both
summands `M`-stable, `charpoly M = charpoly(M|_P) charpoly(M|_R)`. -/
theorem charpoly_eq_mul_of_isCompl {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {M : Module.End K E} {P R : Submodule K E} (h : IsCompl P R)
    (hP : ∀ v ∈ P, M v ∈ P) (hR : ∀ v ∈ R, M v ∈ R) :
    M.charpoly = (M.restrict hP).charpoly * (M.restrict hR).charpoly := by
  obtain ⟨e, he⟩ : ∃ e : (P × R) ≃ₗ[K] E, ∀ q : P × R, e q = (q.1 : E) + (q.2 : E) :=
    ⟨Submodule.prodEquivOfIsCompl P R h, Submodule.coe_prodEquivOfIsCompl' P R h⟩
  have hφ : e.symm.conj M = (M.restrict hP).prodMap (M.restrict hR) := by
    refine LinearMap.ext fun q => e.injective ?_
    change e (e.symm (M (e q))) = _
    rw [LinearEquiv.apply_symm_apply, he, he, map_add]
    simp [LinearMap.coe_restrict_apply]
  rw [← LinearEquiv.charpoly_conj e.symm M, hφ, LinearMap.charpoly_prodMap]

/-- If `det f ≠ 0`, the trailing coefficient of `charpoly f` is `(−1)^{dim} det f`. -/
theorem trailingCoeff_charpoly_of_det_ne_zero {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] {f : Module.End K E} (h : LinearMap.det f ≠ 0) :
    f.charpoly.trailingCoeff = (-1) ^ Module.finrank K E * LinearMap.det f := by
  have hc0 : f.charpoly.coeff 0 ≠ 0 := by
    intro h0
    have := LinearMap.det_eq_sign_charpoly_coeff f
    rw [h0, mul_zero] at this
    exact h this
  rw [Polynomial.trailingCoeff_eq_coeff_zero hc0, LinearMap.det_eq_sign_charpoly_coeff, ← mul_assoc,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The trailing coefficient of the characteristic polynomial of `0` is `1`. -/
theorem trailingCoeff_charpoly_zero {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] :
    (0 : Module.End K E).charpoly.trailingCoeff = 1 := by
  simp [LinearMap.charpoly_zero, Polynomial.trailingCoeff_X_pow]

/-- **Trailing coefficient from a nilpotent/invertible splitting**: if `E = P ⊕ R` with both
summands `f`-stable, `f` nilpotent on `P` and invertible on `R`, the trailing coefficient of the
characteristic polynomial of `f` is `(−1)^{dim R} det(f|_R)`. -/
theorem trailingCoeff_charpoly_of_isCompl_of_isNilpotent {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] {f : Module.End K E}
    {P R : Submodule K E} (h : IsCompl P R) (hP : ∀ v ∈ P, f v ∈ P) (hR : ∀ v ∈ R, f v ∈ R)
    (hnil : IsNilpotent (f.restrict hP)) (hdet : LinearMap.det (f.restrict hR) ≠ 0) :
    f.charpoly.trailingCoeff = (-1) ^ Module.finrank K R * LinearMap.det (f.restrict hR) := by
  rw [charpoly_eq_mul_of_isCompl h hP hR, Polynomial.trailingCoeff_mul,
    hnil.charpoly_eq_X_pow_finrank, Polynomial.trailingCoeff_X_pow, one_mul,
    trailingCoeff_charpoly_of_det_ne_zero hdet]

/-- If `E = L ⊕ C` with `L = ker f` and `C` stable under `f`, then `f|_C` is invertible and the
trailing coefficient of the characteristic polynomial of `f` is `± det (f|_C)`. -/
theorem trailingCoeff_charpoly_of_isCompl {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {f : Module.End K E} {L C : Submodule K E} (hcompl : IsCompl L C)
    (hker : LinearMap.ker f = L) (hC : ∀ x ∈ C, f x ∈ C) :
    LinearMap.det (f.restrict hC) ≠ 0 ∧ (LinearMap.charpoly f).trailingCoeff =
      (-1) ^ Module.finrank K C * LinearMap.det (f.restrict hC) := by
  have hL : ∀ x ∈ L, f x ∈ L := fun x hx => by
    rw [← hker, LinearMap.mem_ker] at hx ⊢
    rw [hx, map_zero]
  have hdet0 : LinearMap.det (f.restrict hC) ≠ 0 := by
    rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, eq_bot_iff]
    intro Y hY
    rw [LinearMap.mem_ker] at hY
    have hY' : (Y : E) ∈ L := by
      rw [← hker, LinearMap.mem_ker]
      have := congrArg Subtype.val hY
      simpa using this
    have : (Y : E) ∈ L ⊓ C := ⟨hY', Y.property⟩
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at this
    exact (Submodule.mem_bot K).mpr (Subtype.ext this)
  have hzL : f.restrict hL = 0 := by
    refine LinearMap.ext fun X => Subtype.ext ?_
    have hX : (X : E) ∈ LinearMap.ker f := hker ▸ X.property
    rw [LinearMap.mem_ker] at hX
    simpa [LinearMap.coe_restrict_apply] using hX
  exact ⟨hdet0, trailingCoeff_charpoly_of_isCompl_of_isNilpotent hcompl hL hC
    (hzL ▸ IsNilpotent.zero) hdet0⟩

/-- Continuity of `x ↦ det (N_x|_C)` for a family `N_x` of endomorphisms of `E` stabilizing `C`,
when `E` embeds linearly into a finite-dimensional space `A` with its module topology and
`x ↦ ι (N_x v)` is continuous for each `v`. -/
theorem continuous_det_restrict_of_continuous {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] {X : Type*} [TopologicalSpace X] {E A : Type*} [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [AddCommGroup A] [Module K A] [TopologicalSpace A]
    [IsModuleTopology K A] (ι : E →ₗ[K] A) (hι : Function.Injective ι) (N : X → Module.End K E)
    (hN : ∀ v, Continuous fun x => ι (N x v)) (C : Submodule K E)
    (hC : ∀ x, ∀ v ∈ C, N x v ∈ C) :
    Continuous fun x => LinearMap.det ((N x).restrict (hC x)) := by
  classical
  refine continuous_det_of_continuous_repr (Module.Free.chooseBasis K C) _ fun c i =>
    continuous_repr_of_continuous (ι ∘ₗ C.subtype) (hι.comp C.injective_subtype)
      (fun x => (N x).restrict (hC x)) (fun v => ?_) _ c i
  simpa [LinearMap.coe_restrict_apply] using hN v

/-- A semisimple endomorphism has `ker f ∩ Im f = 0`. -/
theorem disjoint_ker_range_of_isSemisimple {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {f : Module.End K V} (hf : f.IsSemisimple) : Disjoint (LinearMap.ker f) (LinearMap.range f) := by
  obtain ⟨q, hq, hc⟩ := Module.End.isSemisimple_iff.mp hf (LinearMap.ker f)
    ((Module.End.mem_invtSubmodule f).mpr fun v hv => by
      simp only [Submodule.mem_comap, LinearMap.mem_ker] at hv ⊢; simp [hv])
  have hrange : LinearMap.range f ≤ q := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨k, hk, c, hc', rfl⟩ := Submodule.mem_sup.mp (hc.codisjoint.eq_top ▸ Submodule.mem_top :
      v ∈ LinearMap.ker f ⊔ q)
    rw [map_add, LinearMap.mem_ker.mp hk, zero_add]
    exact (Module.End.mem_invtSubmodule f).mp hq hc'
  exact hc.disjoint.mono_right hrange


/-- A semisimple endomorphism of a finite-dimensional space has `E = ker f ⊕ im f`. -/
theorem isCompl_ker_range_of_isSemisimple {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : Module.End K V} (hf : f.IsSemisimple) :
    IsCompl (LinearMap.ker f) (LinearMap.range f) := by
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 (disjoint_ker_range_of_isSemisimple hf)
  have := LinearMap.finrank_range_add_finrank_ker f
  omega

/-- **A conjugate of a unit by a scalar multiple**: in a finite-dimensional algebra, if
`g u g⁻¹ = c • u` for a unit `u`, then `c ^ dim A = 1` (apply `Algebra.norm`). -/
theorem pow_finrank_eq_one_of_conj_eq_smul {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {u g : Aˣ} {c : K}
    (h : ((g * u * g⁻¹ : Aˣ) : A) = c • (u : A)) : c ^ Module.finrank K A = 1 := by
  have := congrArg (Algebra.norm K) h
  rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, Units.val_mul, Units.val_mul,
    map_mul, map_mul, mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul] at this
  exact (mul_eq_right₀ ((u.isUnit.map (Algebra.norm K)).ne_zero)).1 this.symm

section Restrict

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An endomorphism commuting with `A` preserves `ker (A − 1)`. -/
theorem mapsTo_ker_sub_one_of_commute {A M : Module.End K V} (h : Commute A M) :
    ∀ v ∈ LinearMap.ker (A - 1), M v ∈ LinearMap.ker (A - 1) := by
  have := Module.End.mapsTo_genEigenspace_of_comm h 1 1
  rw [Module.End.genEigenspace_one, one_smul] at this
  exact fun v hv => this hv

/-- An endomorphism commuting with `A` preserves `im A`. -/
theorem mapsTo_range_of_commute {A M : Module.End K V} (h : Commute A M) :
    ∀ v ∈ LinearMap.range A, M v ∈ LinearMap.range A := by
  rintro _ ⟨w, rfl⟩
  exact ⟨M w, LinearMap.congr_fun h.eq w⟩

/-- An endomorphism commuting with `A` preserves `im (A − 1)`. -/
theorem mapsTo_range_sub_one_of_commute {A M : Module.End K V} (h : Commute A M) :
    ∀ v ∈ LinearMap.range (A - 1), M v ∈ LinearMap.range (A - 1) :=
  mapsTo_range_of_commute (h.sub_left (Commute.one_left M))

/-- For `M` preserving `P` and `π` a retraction onto `P`, `π ∘ M ∘ ι = M|_P`. -/
theorem comp_comp_subtype_eq_restrict {P : Submodule K V} {π : V →ₗ[K] P}
    (hπ : ∀ w : P, π w = w) {M : Module.End K V} (hM : ∀ v ∈ P, M v ∈ P) :
    π ∘ₗ M ∘ₗ P.subtype = M.restrict hM := by
  ext w
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  rw [show M w = ((M.restrict hM w : P) : V) from rfl, hπ]

/-- `M ↦ det(π ∘ M ∘ ι)` for a submodule `P` and a linear map `π : V → P` is continuous. -/
theorem continuous_det_comp_comp_subtype [TopologicalSpace K] [IsTopologicalRing K]
    [FiniteDimensional K V] [TopologicalSpace (Module.End K V)]
    [IsModuleTopology K (Module.End K V)] (P : Submodule K V) (π : V →ₗ[K] P) :
    Continuous fun M : Module.End K V => LinearMap.det (π ∘ₗ M ∘ₗ P.subtype) := by
  classical
  let b := Module.Free.chooseBasis K P
  refine continuous_det_of_continuous_repr b _ fun v i => ?_
  let L : Module.End K V →ₗ[K] K :=
    { toFun := fun M => b.repr (π (M v)) i
      map_add' := fun M N => by simp
      map_smul' := fun c M => by simp }
  exact IsModuleTopology.continuous_of_linearMap L

/-- `det M = det(M|_K) det(M|_R)` for `V = K ⊕ R` with both summands `M`-stable. -/
theorem det_eq_det_restrict_mul_det_restrict [FiniteDimensional K V] {P R : Submodule K V}
    (h : IsCompl P R) {M : Module.End K V} (hP : ∀ v ∈ P, M v ∈ P) (hR : ∀ v ∈ R, M v ∈ R) :
    LinearMap.det M = LinearMap.det (M.restrict hP) * LinearMap.det (M.restrict hR) := by
  rw [LinearMap.det_eq_det_mul_det P M hP, LinearMap.det_mapQ_of_isCompl h M hP]
  congr 2
  exact comp_comp_subtype_eq_restrict (Submodule.projectionOnto_apply_left h.symm) hR

/-- The determinant of a restriction depends only on the map and the subspace. -/
theorem det_restrict_congr {W : Type*} [AddCommGroup W] [Module K W] {f f' : W →ₗ[K] W}
    {E E' : Submodule K W} (hf : f = f') (hE : E = E') (h : Set.MapsTo f E E)
    (h' : Set.MapsTo f' E' E') : LinearMap.det (f.restrict h) = LinearMap.det (f'.restrict h') := by
  subst hf hE; rfl

/-- The determinant of a restriction to a submodule `P'` of a submodule `P` is that of the
restriction to the image of `P'` in `V`. -/
theorem det_restrict_restrict {M : Module.End K V} {P : Submodule K V} (hP : ∀ v ∈ P, M v ∈ P)
    {P' : Submodule K P} (hP' : ∀ w ∈ P', M.restrict hP w ∈ P')
    (hPP' : ∀ v ∈ P'.map P.subtype, M v ∈ P'.map P.subtype) :
    LinearMap.det ((M.restrict hP).restrict hP') = LinearMap.det (M.restrict hPP') := by
  let e : P' ≃ₗ[K] P'.map P.subtype := Submodule.equivMapOfInjective _ P.injective_subtype P'
  have h : e.conj ((M.restrict hP).restrict hP') = M.restrict hPP' := by
    ext w
    obtain ⟨k, rfl⟩ := e.surjective w
    simp [LinearEquiv.conj_apply, e, LinearMap.coe_restrict_apply]
  rw [← h]
  exact (LinearMap.det_conj _ e).symm

end Restrict

/-! ## Base change of a direct sum -/

noncomputable section

open Module
open scoped TensorProduct

section BaseChangeSum

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
variable (L : Type*) [Field L] [Algebra F L]
variable {U B : Submodule F V} (hc : IsCompl U B)

/-- `L ⊗ U × L ⊗ B ≃ L ⊗ V` for `V = U ⊕ B`. -/
def bcProdEquiv : ((L ⊗[F] U) × (L ⊗[F] B)) ≃ₗ[L] (L ⊗[F] V) :=
  (TensorProduct.prodRight F L L U B).symm.trans
    ((Submodule.prodEquivOfIsCompl U B hc).baseChange F L _ _)

theorem bcProdEquiv_inl (x : L) (a : U) : bcProdEquiv L hc (x ⊗ₜ a, 0) = x ⊗ₜ (a : V) := by
  have h : ((x ⊗ₜ[F] a, 0) : (L ⊗[F] U) × (L ⊗[F] B)) = (x ⊗ₜ a, x ⊗ₜ (0 : B)) := by
    rw [TensorProduct.tmul_zero]
  rw [bcProdEquiv, LinearEquiv.trans_apply, h, TensorProduct.prodRight_symm_tmul,
    LinearEquiv.baseChange_tmul, Submodule.coe_prodEquivOfIsCompl']
  simp

theorem bcProdEquiv_inr (x : L) (b : B) : bcProdEquiv L hc (0, x ⊗ₜ b) = x ⊗ₜ (b : V) := by
  have h : ((0, x ⊗ₜ[F] b) : (L ⊗[F] U) × (L ⊗[F] B)) = (x ⊗ₜ (0 : U), x ⊗ₜ b) := by
    rw [TensorProduct.tmul_zero]
  rw [bcProdEquiv, LinearEquiv.trans_apply, h, TensorProduct.prodRight_symm_tmul,
    LinearEquiv.baseChange_tmul, Submodule.coe_prodEquivOfIsCompl']
  simp

/-- The map `c` on `U_L`, `1` on `B_L`. -/
def scaleBC (c : Lˣ) : (L ⊗[F] V) ≃ₗ[L] (L ⊗[F] V) :=
  (bcProdEquiv L hc).symm.trans
    (((LinearEquiv.smulOfUnit c).prodCongr (LinearEquiv.refl L _)).trans (bcProdEquiv L hc))

theorem scaleBC_tmul_left (c : Lˣ) (x : L) {a : V} (ha : a ∈ U) :
    scaleBC L hc c (x ⊗ₜ a) = (c * x : L) ⊗ₜ a := by
  rw [scaleBC, LinearEquiv.trans_apply, ← bcProdEquiv_inl L hc x ⟨a, ha⟩,
    LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]
  change bcProdEquiv L hc ((c : L) • x ⊗ₜ[F] (⟨a, ha⟩ : U), 0) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, bcProdEquiv_inl]

theorem scaleBC_tmul_right (c : Lˣ) (x : L) {b : V} (hb : b ∈ B) :
    scaleBC L hc c (x ⊗ₜ b) = x ⊗ₜ b := by
  rw [scaleBC, LinearEquiv.trans_apply, ← bcProdEquiv_inr L hc x ⟨b, hb⟩,
    LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]
  congr 1

theorem det_scaleBC [FiniteDimensional F V] (c : Lˣ) :
    LinearMap.det (scaleBC L hc c : (L ⊗[F] V) →ₗ[L] (L ⊗[F] V)) = (c : L) ^ finrank F U := by
  have : (scaleBC L hc c : (L ⊗[F] V) →ₗ[L] (L ⊗[F] V)) =
      (bcProdEquiv L hc : ((L ⊗[F] U) × (L ⊗[F] B)) →ₗ[L] (L ⊗[F] V)) ∘ₗ
        (((c : L) • LinearMap.id : (L ⊗[F] U) →ₗ[L] (L ⊗[F] U)).prodMap LinearMap.id) ∘ₗ
          ((bcProdEquiv L hc).symm : (L ⊗[F] V) →ₗ[L] ((L ⊗[F] U) × (L ⊗[F] B))) := by
    ext x
    rfl
  rw [this, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one,
    LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_baseChange]

end BaseChangeSum

section BCInduction

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
variable {L : Type*} [Field L] [Algebra F L]

/-- Induction over the base change of a submodule. -/
theorem mem_baseChange_induction {p : Submodule F V} {P : L ⊗[F] V → Prop}
    (hadd : ∀ x y, P x → P y → P (x + y)) (htmul : ∀ (c : L) (v : V), v ∈ p → P (c ⊗ₜ v))
    {w : L ⊗[F] V} (hw : w ∈ p.baseChange L) : P w := by
  obtain ⟨x, rfl⟩ := hw
  induction x using TensorProduct.inductionOn with
  | tmul c v => exact htmul c v v.property
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy

end BCInduction

end

end GSpinGGP
