/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviLie
import GSpinGGP.GGP.LeviTransport
import GSpinGGP.GGP.ParabolicLie
import GSpinGGP.Foundations.DescentJacobianDet
import GSpinGGP.Foundations.SoProdCharpoly

/-!
# `det(1 − Ad t)` on `so(V)/so(V)_x` and on `𝔫/𝔫_x`

Let `V = W ⊕ Z` with `dim Z = 2r + 1`, let `x, t ∈ GSpin(W)` commute, and write `J(M)` for
`det(1 − t)` on `M/M^x` (`jacDet`), for a space `M` on which `GSpin(W)` acts.  As
representations of `GSpin(W)`, `so(V)` is an extension of `Hom(Z, W) ≅ W^{2r+1}` by
`so(W) ⊕ so(Z)`, with trivial action on `so(Z)`, and `𝔫 = Lie(N)` is an extension of `W^r` by a
space with trivial action.  Hence, for `x` semisimple,

  `J(so(V)) = J(so(W)) · J(W)^{2r+1}` (`jacS_soSub_QV`), `J(𝔫) = J(W)^r` (`jacS_flagUnipLie`).

This is the computation behind `D^G(x) D^H(x)^{-2} = det(1 − x)|_{W''_x}` (Beuzart-Plessis,
Astérisque 418, (11.2.1), p. 239; Thesis (6.5.9)).
-/

open Module CliffordAlgebra

noncomputable section

namespace GSpinGGP

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F] (d : GGPData F)

/-- `P(x)` and `P(t)` commute for commuting `x`, `t ∈ GSpin(W)`. -/
theorem commute_specP {x t : GSpin d.QW} (h : Commute x t) :
    Commute (specP d.QW x : Module.End F (Fin d.m → F)) (specP d.QW t) :=
  LinearMap.ext fun w => by
    change specP d.QW x (specP d.QW t w) = specP d.QW t (specP d.QW x w)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, h.eq]

/-- `det(1 − P(t))` on `im(P(x) − 1) = W''_x`. -/
def jacW {x t : GSpin d.QW} (h : Commute x t) : F := jacDet _ _ (d.commute_specP h)

/-- `Ad (incl a)` preserves `S ⊆ C(V)` for every `a ∈ GSpin(W)`. -/
def InclStable (S : Submodule F (CliffordAlgebra d.QV)) : Prop :=
  ∀ a : GSpin d.QW, ∀ X ∈ S, conjAd F ((d.incl a : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) X ∈ S

variable {d}

/-- `det(1 − Ad t)` on `S/S^x`, for `x, t ∈ GSpin(W)` commuting and `S ⊆ C(V)` stable. -/
def jacS {S : Submodule F (CliffordAlgebra d.QV)} (hS : d.InclStable S) {x t : GSpin d.QW}
    (h : Commute x t) : F :=
  jacDet (conjAdOn S _ (hS x)) (conjAdOn S _ (hS t))
    (commute_conjAdOn ((h.map d.incl).map (GSpin d.QV).subtype) _ _)

theorem soSub_QV_inclStable : d.InclStable (soSub d.QV).toSubmodule :=
  fun a _ hX => conj_mem_soSub (d.incl a) hX

theorem flagUnipLie_inclStable : d.InclStable (flagUnipLie d.QV d.flag).toSubmodule :=
  fun a _ hX => conj_mem_flagUnipLie (d.incl_mem_flagStab a) hX

/-- The part of `S` whose elements act on the vectors `z i ∈ Z` with zero `W`-component. -/
def cornerKer (S : Submodule F (CliffordAlgebra d.QV)) {I : Type*} (z : I → d.Z) :
    Submodule F (CliffordAlgebra d.QV) :=
  S ⊓ ⨅ i, LinearMap.ker (LinearMap.fst F (Fin d.m → F) d.Z ∘ₗ
    LinearMap.applyₗ ((0, z i) : d.V) ∘ₗ adV d.QV)

theorem mem_cornerKer {S : Submodule F (CliffordAlgebra d.QV)} {I : Type*} {z : I → d.Z}
    {X : CliffordAlgebra d.QV} :
    X ∈ cornerKer S z ↔ X ∈ S ∧ ∀ i, (adV d.QV X ((0, z i) : d.V)).1 = 0 := by
  simp [cornerKer]

/-- `(adV (Ad(a) X) (0, z))_W = P(a) (adV X (0, z))_W`. -/
theorem fst_adV_conj_inr (a : GSpin d.QW) {X : CliffordAlgebra d.QV} (hX : X ∈ gspin d.QV)
    (z : d.Z) :
    (adV d.QV (conjAd F ((d.incl a : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) X)
      ((0, z) : d.V)).1 = specP d.QW a (adV d.QV X ((0, z) : d.V)).1 := by
  rw [conjAd_apply, adV_conj _ hX, ← map_inv, d.specP_incl_inr]
  exact congrArg Prod.fst (d.specP_incl_apply a _ _)

theorem cornerKer_inclStable {S : Submodule F (CliffordAlgebra d.QV)}
    (hS : d.InclStable S) (hso : S ≤ (soSub d.QV).toSubmodule) {I : Type*} (z : I → d.Z) :
    d.InclStable (cornerKer S z) := fun a X hX => by
  rw [mem_cornerKer] at hX ⊢
  exact ⟨hS a X hX.1, fun i => by rw [fst_adV_conj_inr a (hso hX.1).1, hX.2 i, map_zero]⟩

/-- **The extension of `W^I` by `cornerKer S z`**: if the `W`-components of the values of `adV X`
at the `z i` can be prescribed by `X ∈ S`, then `J(S) = J(cornerKer S z) · J(W)^{|I|}`. -/
theorem jacS_eq_mul {S : Submodule F (CliffordAlgebra d.QV)} (hS : d.InclStable S)
    (hso : S ≤ (soSub d.QV).toSubmodule) {I : Type*} [Fintype I] (z : I → d.Z)
    (hsurj : ∀ w : I → Fin d.m → F, ∃ X ∈ S, ∀ i, (adV d.QV X ((0, z i) : d.V)).1 = w i)
    {x t : GSpin d.QW} (h : Commute x t)
    (hs : IsSS F (((d.incl x : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV)) :
    jacS hS h = jacS (cornerKer_inclStable hS hso z) h * d.jacW h ^ Fintype.card I := by
  let q : S →ₗ[F] (I → Fin d.m → F) := LinearMap.pi fun i =>
    (LinearMap.fst F (Fin d.m → F) d.Z ∘ₗ LinearMap.applyₗ ((0, z i) : d.V) ∘ₗ adV d.QV) ∘ₗ
      S.subtype
  have hq : ∀ X : S, ∀ i, q X i = (adV d.QV X ((0, z i) : d.V)).1 := fun _ _ => rfl
  have hpi : Commute (LinearMap.piMap fun _ : I => (specP d.QW x : Module.End F (Fin d.m → F)))
      (LinearMap.piMap fun _ : I => (specP d.QW t : Module.End F (Fin d.m → F))) :=
    LinearMap.ext fun v => funext fun i => LinearMap.congr_fun (d.commute_specP h).eq (v i)
  have hqa : ∀ (a : GSpin d.QW) (X : S), q (conjAdOn S _ (hS a) X) =
      (LinearMap.piMap fun _ : I => (specP d.QW a : Module.End F (Fin d.m → F))) (q X) :=
    fun a X => funext fun i => fst_adV_conj_inr a (hso X.2).1 (z i)
  rw [jacW, ← jacDet_piMap (d.commute_specP h) hpi]
  refine jacDet_eq_mul_of_exact (i := Submodule.inclusion inf_le_left) (p := q)
    (Submodule.inclusion_injective _) (fun X => ⟨fun h0 => ?_, ?_⟩) (fun w => ?_) _ _ _
    (fun _ => rfl) (fun _ => rfl) (hqa x) (hqa t) (disjoint_ker_range_conjAdOn hs _)
  · exact ⟨⟨X, mem_cornerKer.2 ⟨X.2, fun i => congrFun h0 i⟩⟩, rfl⟩
  · rintro ⟨Y, rfl⟩
    exact funext fun i => (mem_cornerKer.1 Y.2).2 i
  · obtain ⟨X, hX, hw⟩ := hsurj w
    exact ⟨⟨X, hX⟩, funext hw⟩

/-! ### The parts of `so(V)` and `𝔫` preserving `Z` -/

/-- An element of `Z_r = Z_•^{top}` has zero `W`-component. -/
theorem fst_eq_zero_of_mem_flag_top {v : d.V} (hv : v ∈ d.flag.top) : v.1 = 0 :=
  (d.span_flag_le _ hv).1

theorem flagWt_flag_one : flagWt d.flag 1 = d.flag.top := by
  rw [d.flag.flagWt_of_pos le_rfl, IsotropicFlag.top]
  congr 1
  simp [IsotropicFlag.idx, Fin.ext_iff]

theorem flagWt_flag_zero :
    flagWt d.flag 0 = (bform d.QV).orthogonal d.flag.top := by
  rw [d.flag.flagWt_of_nonpos le_rfl, IsotropicFlag.top]
  congr 2
  simp [IsotropicFlag.idx, Fin.ext_iff]

/-- For `X ∈ so(V)` with `X Z ⊆ Z`, so that `X = X_W ⊕ X_Z` with `X_W ∈ so(W)`:
`Ad(a) X − X = Ad(a) X_W − X_W` for `a ∈ GSpin(W)`. -/
theorem exists_conj_sub_eq_map {X : CliffordAlgebra d.QV} (hX : X ∈ soSub d.QV)
    (hZ : ∀ z : d.Z, (adV d.QV X ((0, z) : d.V)).1 = 0) :
    ∃ Y ∈ soSub d.QW, (∀ w, adV d.QW Y w = (adV d.QV X ((w, 0) : d.V)).1) ∧
      ∀ a : GSpin d.QW,
        conjAd F ((d.incl a : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) X - X =
          CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
            (conjAd F (a : (CliffordAlgebra d.QW)ˣ) Y - Y) := by
  set M : Module.End F d.V := adV d.QV X with hM
  have hsk : ∀ u v : d.V, bform d.QV (M u) v = -bform d.QV u (M v) := bform_adV hX.1
  -- `X W ⊆ W`, by skewness
  have hW : ∀ w : Fin d.m → F, (M ((w, 0) : d.V)).2 = 0 := fun w => by
    refine (isNondeg_iff d.QZ).1 (isNondeg_splitOddForm d.r d.ν.ne_zero) _ fun z => ?_
    have h := hsk ((w, 0) : d.V) ((0, z) : d.V)
    rw [bform_prod, bform_prod, hZ z] at h
    simpa using h
  obtain ⟨Y, hY, hYM⟩ := exists_mem_soSub_adV_eq d.nondeg
    (LinearMap.fst F (Fin d.m → F) d.Z ∘ₗ M ∘ₗ LinearMap.inl F (Fin d.m → F) d.Z) fun u w => by
      have h := hsk ((u, 0) : d.V) ((w, 0) : d.V)
      rw [bform_prod, bform_prod, hW u, hW w] at h
      simpa using h
  have hYa : ∀ w, adV d.QW Y w = (M ((w, 0) : d.V)).1 := fun w => LinearMap.congr_fun hYM w
  refine ⟨Y, hY, hYa, fun a => ?_⟩
  have hY' : conjAd F (a : (CliffordAlgebra d.QW)ˣ) Y - Y ∈ soSub d.QW :=
    sub_mem (conj_mem_soSub a hY) hY
  refine eq_of_mem_soSub_of_adV_eq d.nondeg_QV (sub_mem (conj_mem_soSub (d.incl a) hX) hX)
    (map_mem_soSub d.nondeg _ hY') (LinearMap.ext fun ⟨w, z⟩ => ?_)
  -- both sides send `(w, z)` to `(P(a) Y P(a)⁻¹ w − Y w, 0)`
  have hMd : ∀ (w : Fin d.m → F) (z : d.Z),
      M ((w, z) : d.V) = (adV d.QW Y w, (M ((0, z) : d.V)).2) := fun w z => by
    have e : ((w, z) : d.V) = (w, 0) + (0, z) := by simp
    rw [e, map_add]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, hZ z, add_zero, hYa]
    · rw [Prod.snd_add, hW w, zero_add]
  have hr := adV_map_apply (QuadraticMap.Isometry.inl d.QW d.QZ) hY'.1 w (u := ((0, z) : d.V))
    fun w' => by simp
  have e : (QuadraticMap.Isometry.inl d.QW d.QZ w + (0, z) : d.V) = (w, z) := by simp
  rw [e] at hr
  refine Eq.trans ?_ hr.symm
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, conjAd_apply, conjAd_apply,
    adV_conj _ hX.1, adV_conj _ hY.1, ← map_inv, d.specP_incl_apply a⁻¹]
  change specP d.QV (d.incl a) (M (_, z)) - M (w, z) = _
  rw [hMd _ z, hMd w z, d.specP_incl_apply]
  exact Prod.ext rfl (sub_self _)

/-- `Ad(incl a) φ(Y) = φ(Ad(a) Y)` for `φ : C(W) → C(V)`. -/
theorem conjAd_incl_map (a : GSpin d.QW) (Y : CliffordAlgebra d.QW) :
    conjAd F ((d.incl a : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ)
        (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) Y) =
      CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)
        (conjAd F (a : (CliffordAlgebra d.QW)ˣ) Y) := by
  rw [conjAd_apply, conjAd_apply, map_mul, map_mul, ← Subgroup.coe_inv, ← Subgroup.coe_inv,
    ← map_inv]
  exact congrArg₂ (· * _ * ·) (GSpin.coe_map _ _ a) (GSpin.coe_map _ _ a⁻¹)

/-- `det(1 − Ad t)` on `so(W)/so(W)_x`. -/
def jacSoW {x t : GSpin d.QW} (h : Commute x t) : F :=
  jacDet (conjAdOn (soSub d.QW).toSubmodule (x : (CliffordAlgebra d.QW)ˣ) fun _ => conj_mem_soSub x)
    (conjAdOn (soSub d.QW).toSubmodule (t : (CliffordAlgebra d.QW)ˣ) fun _ => conj_mem_soSub t)
    (commute_conjAdOn (h.map (GSpin d.QW).subtype) _ _)

/-- The functions `i ↦ (X z_{-i-1})_W`, `0 ≤ i < r`, for `X ∈ 𝔫`, are all functions `Fin r → W`. -/
private theorem exists_mem_flagUnipLie_adV_fst_eq (w : Fin d.r → Fin d.m → F) :
    ∃ X ∈ (flagUnipLie d.QV d.flag).toSubmodule, ∀ i : Fin d.r,
      (adV d.QV X ((0, zvec d.r (-(i : ℤ) - 1)) : d.V)).1 = w i := by
  have hν : (4 * (d.ν : F)) ≠ 0 := by
    have h2 : (2 : F) ≠ 0 := (isUnit_of_invertible (2 : F)).ne_zero
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) d.ν.ne_zero
  -- `X = Σ_j [ι z_{j+1}, ι(c w_j)]` with `c = −(4ν)⁻¹`
  let u : Fin d.r → d.V := fun j => (-(4 * (d.ν : F))⁻¹ • w j, 0)
  refine ⟨∑ j : Fin d.r, (ι d.QV (d.zV ((j : ℤ) + 1)) * ι d.QV (u j) -
    ι d.QV (u j) * ι d.QV (d.zV ((j : ℤ) + 1))), sum_mem fun j _ =>
      commutator_ι_mem_flagUnipLie ?_ ?_, fun i => ?_⟩
  · rw [flagWt_flag_one]
    change _ ∈ Submodule.span F (Set.range fun k : Fin d.r => d.zV ((d.r : ℤ) - (k : ℕ)))
    exact Submodule.subset_span ⟨⟨d.r - 1 - j, by omega⟩, congrArg d.zV (by
      change (d.r : ℤ) - ((d.r - 1 - (j : ℕ) : ℕ) : ℤ) = (j : ℤ) + 1
      omega)⟩
  · rw [flagWt_flag_zero]
    exact d.inl_mem_orthogonal_top _
  · have hpu : ∀ j, QuadraticMap.polar d.QV (u j)
        ((0, zvec d.r (-(i : ℤ) - 1)) : d.V) = 0 := fun j => by simp [u]
    have hpz : ∀ j : Fin d.r, QuadraticMap.polar d.QV (d.zV ((j : ℤ) + 1))
        ((0, zvec d.r (-(i : ℤ) - 1)) : d.V) = if j = i then 2 * (d.ν : F) else 0 := fun j => by
      rw [polar_eq_two_mul_bform]
      change 2 * bform d.QV (d.zV _) (d.zV (-(i : ℤ) - 1)) = _
      rw [d.bform_QV_zV, QZ, bform_splitOddForm_zvec _ _ (by rw [abs_le]; omega)
        (by rw [abs_le]; omega)]
      by_cases hji : j = i
      · rw [ite_eq_left hji, ite_eq_left (by rw [hji]; ring)]
      · rw [ite_eq_right hji, ite_eq_right fun h0 => hji (Fin.ext (by omega)), mul_zero]
    rw [map_sum, LinearMap.sum_apply, Prod.fst_sum, Finset.sum_eq_single i]
    · rw [map_sub, LinearMap.sub_apply, adV_ι_mul_ι, adV_ι_mul_ι, hpu, hpz, ite_eq_left rfl]
      simp only [zero_smul, zero_sub, sub_zero, u, Prod.fst_sub, Prod.fst_neg, Prod.smul_fst,
        smul_smul]
      rw [← neg_smul, ← sub_smul]
      convert one_smul F (w i) using 2
      field_simp
      ring
    · intro j _ hj
      rw [map_sub, LinearMap.sub_apply, adV_ι_mul_ι, adV_ι_mul_ι, hpu, hpz, ite_eq_right hj]
      simp
    · simp

section Semisimple

variable {x t : GSpin d.QW} (h : Commute x t)
  (hs : IsSS F (((d.incl x : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) : CliffordAlgebra d.QV))
include hs

/-- **`J(so(V)) = J(so(W)) · J(W)^{2r+1}`.** -/
theorem jacS_soSub_QV :
    jacS soSub_QV_inclStable h = jacSoW h * d.jacW h ^ (2 * d.r + 1) := by
  let z : Fin (2 * d.r + 1) → d.Z := fun i => Pi.single i 1
  have hsurj : ∀ w : Fin (2 * d.r + 1) → Fin d.m → F, ∃ X ∈ (soSub d.QV).toSubmodule,
      ∀ i, (adV d.QV X ((0, z i) : d.V)).1 = w i := fun w => by
    obtain ⟨M, hM⟩ := SoProd.corner_surjective (Q₁ := d.QW) (Q₂ := d.QZ)
      (isNondeg_splitOddForm d.r d.ν.ne_zero) ((Pi.basisFun F (Fin (2 * d.r + 1))).constr F w)
    obtain ⟨X, hX, hXM⟩ := exists_mem_soSub_adV_eq d.nondeg_QV (M : Module.End F d.V)
      ((mem_skewAdjointLieSubalgebra_bform_iff _).1 M.2)
    refine ⟨X, hX, fun i => ?_⟩
    rw [hXM]
    have := (Pi.basisFun F (Fin (2 * d.r + 1))).constr_basis F w i
    rw [← hM, Pi.basisFun_apply] at this
    exact this
  rw [jacS_eq_mul soSub_QV_inclStable le_rfl z hsurj h hs, Fintype.card_fin]
  congr 1
  -- `so(W) → cornerKer`, whose image contains `(Ad x − 1) cornerKer`
  have hmem : ∀ Y ∈ (soSub d.QW).toSubmodule,
      (CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ)).toLinearMap Y ∈
        cornerKer (soSub d.QV).toSubmodule z := fun Y hY => by
    refine mem_cornerKer.2 ⟨map_mem_soSub d.nondeg _ hY, fun i => ?_⟩
    have := adV_map_apply (QuadraticMap.Isometry.inl d.QW d.QZ) hY.1 0 (u := ((0, z i) : d.V))
      fun w' => by simp
    rw [map_zero, map_zero, map_zero, zero_add] at this
    exact congrArg Prod.fst this
  refine jacDet_eq_of_range_le (i := LinearMap.restrict _ hmem) (fun Y Y' hYY => ?_) _ _
    (fun Y => Subtype.ext (conjAd_incl_map x Y)) (fun Y => Subtype.ext (conjAd_incl_map t Y))
    (fun X => ?_) (disjoint_ker_range_conjAdOn hs _)
  · exact Subtype.ext (map_injective_of_injective _ (injective_of_isNondeg _ d.nondeg)
      (congrArg Subtype.val hYY))
  · obtain ⟨hX, hXz⟩ := mem_cornerKer.1 X.2
    have hL : LinearMap.fst F (Fin d.m → F) d.Z ∘ₗ adV d.QV (X : CliffordAlgebra d.QV) ∘ₗ
        LinearMap.inr F (Fin d.m → F) d.Z = 0 :=
      (Pi.basisFun F (Fin (2 * d.r + 1))).ext fun i => by
        rw [Pi.basisFun_apply]; exact hXz i
    obtain ⟨Y, hY, -, hXY⟩ := exists_conj_sub_eq_map hX fun z => LinearMap.congr_fun hL z
    exact ⟨⟨_, sub_mem (conj_mem_soSub x hY) hY⟩, Subtype.ext (hXY x).symm⟩

/-- **`J(𝔫) = J(W)^r`.** -/
theorem jacS_flagUnipLie : jacS flagUnipLie_inclStable h = d.jacW h ^ d.r := by
  let z : Fin d.r → d.Z := fun i => zvec d.r (-(i : ℤ) - 1)
  -- restrict to the corner `X ↦ (X z_{-i-1})_W`; what is left has trivial Jacobian
  rw [jacS_eq_mul flagUnipLie_inclStable (fun X hX => hX.1) z
    exists_mem_flagUnipLie_adV_fst_eq h hs, Fintype.card_fin]
  convert one_mul _
  refine jacDet_eq_one _ fun X => sub_eq_zero.1 (Subtype.ext ?_)
  obtain ⟨hX, hXz⟩ := mem_cornerKer.1 X.2
  obtain ⟨hXso, -, hXtop⟩ := mem_flagUnipLie_iff_sub.1 hX
  -- `X` maps `Z` to `Z`: on `z_{-i-1}` by definition, on the other `z_k` as it raises the flag
  have hL : LinearMap.fst F (Fin d.m → F) d.Z ∘ₗ adV d.QV (X : CliffordAlgebra d.QV) ∘ₗ
      LinearMap.inr F (Fin d.m → F) d.Z = 0 :=
    (Pi.basisFun F (Fin (2 * d.r + 1))).ext fun k => by
      have hk : (Pi.single k 1 : d.Z) = zvec d.r ((k : ℤ) - d.r) := by
        rw [zvec_eq_single _ (by rw [abs_le]; omega)]
        congr 1; ext; simp
      rw [Pi.basisFun_apply, hk]
      by_cases hkr : (k : ℕ) < d.r
      · have := hXz ⟨d.r - 1 - k, by omega⟩
        have e : (-((d.r - 1 - (k : ℕ) : ℕ) : ℤ) - 1) = (k : ℤ) - d.r := by omega
        exact (congrArg (fun l : ℤ => (adV d.QV (X : CliffordAlgebra d.QV)
          ((0, zvec d.r l) : d.V)).1) e).symm.trans this
      · exact fst_eq_zero_of_mem_flag_top
          (hXtop _ (d.zV_nonneg_mem_orthogonal_top (s := (k : ℤ) - d.r) (by omega)))
  -- so `Ad x X − X` comes from some `Y ∈ so(W)`, and `Y = 0` as `X` maps `W` into the flag
  obtain ⟨Y, hY, hYX, hXY⟩ := exists_conj_sub_eq_map hXso fun z => LinearMap.congr_fun hL z
  have hY0 : Y = 0 := eq_of_mem_soSub_of_adV_eq d.nondeg hY (zero_mem _) (LinearMap.ext fun w => by
    rw [hYX, map_zero]
    exact fst_eq_zero_of_mem_flag_top (hXtop _ (d.inl_mem_orthogonal_top w)))
  refine (hXY x).trans ?_
  rw [hY0, map_zero, sub_zero, map_zero]; rfl

end Semisimple

end GGPData

end GSpinGGP
