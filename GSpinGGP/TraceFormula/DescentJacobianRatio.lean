/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.HDescentUnimod
import GSpinGGP.TraceFormula.HDescentLie
import GSpinGGP.GGP.JacobianRatio
import GSpinGGP.GGP.SemisimpleNbhd
import GSpinGGP.Foundations.DescentJacobianLocal

/-!
# The descent Jacobians of `G` and `H`: `η^G = (η^H)² · Δ`

Let `x ∈ GSpin(W)(F)` be semisimple.  For `y ∈ H(F)` commuting with `diag x`,

  `η^G_{diag x}(y) = η^{H̄}_{x̄}(y)² · |det(1 − y_W)|_{W''_x}|` (`descentJac_lie_eq_sq_mul`),

and for `y = ι(h') · diag(t)` with `h' ∈ H'_x(F)`, `t ∈ T_x(F)` and `η^G_{diag x}(y) ≠ 0` the last
factor is `Δ(t)` (`descentJac_lie_hxProd`), so that `η^G(y)^{1/2} = η^H(y) Δ(t)^{1/2}`
(`sqrt_descentJac_lie_hxProd`).  This is Beuzart-Plessis, Astérisque 418, (11.2.5) (p. 240) with
(11.2.1) and (11.2.4), in the form used on p. 251: `η^H_{G,x} = (η^H_x)² (η^G_x)^{-1}` factorizes
through the projection to the torus component (`Δ` is Thesis (6.5.9)).

* On the diagonal (`jacDet_lie`, `jacDet_of_mem_iff`) both sides are computed from
  `J(so(V)) = J(so(W)) J(W)^{2r+1}` and `J(𝔫) = J(W)^r`, where `J(M) = det(1 − t)|_{M/M^x}`:
  `J(𝔤) = J(so(W))² J(W)^{2r+1}` and `J(𝔥⁰) = J(so(W)) J(W)^r`.
* A general `y` is reduced to `diag(y_W)` by contraction (`descentJac_eq_diag_fst`): conjugation by
  `(1, T^k)`, for `T` a cocharacter of the flag fixing `W`, preserves the Jacobians and takes `y` to
  `diag(y_W)` in the limit.

The statements are the same for `F = ℝ` and `F = ℂ`.  The part at diagonal elements is proved for
every local field.  `descentJac_eq_diag_fst` assumes `F` ultrametric only for the continuity of the
normalized absolute value (`continuous_absF`), and the statements at elements of `H_x(F)` assume `F`
`p`-adic because `𝔥⁰`, `hUnit` and `hxProd` are defined there (`HDescentLie.lean`,
`HDescentQuot.lean`, `HDescentUnimod.lean`).
-/

open Module Filter Topology CliffordAlgebra

noncomputable section

namespace GSpinGGP

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GGPData

/-! ### At diagonal elements -/

section Diag

variable {F : Type} [NontriviallyNormedField F] [LocalField F] {d : GGPData F}
  {x t : GSpin d.QW} (h : Commute x t)
  (hs : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))

/-- `diag x` and `diag t` commute in the units of `C(W) × C(V)`. -/
theorem commute_diag_ambient {x t : GSpin d.QW} (h : Commute x t) :
    Commute ((d.diag x : ↥d.G) : d.ambientˣ) ((d.diag t : ↥d.G) : d.ambientˣ) :=
  (h.map d.diag).map d.G.subtype

include hs

/-- **`J(𝔤) = J(so(W)) · J(so(V))`** at diagonal elements: `Ad(diag x) − 1` maps
`𝔤 = gspin(W) ⊕ gspin(V)` into `so(W) ⊕ so(V)`. -/
theorem jacDet_lie :
    jacDet (conjAdOn d.lie.toSubmodule _ fun _ => d.conj_mem_lie (d.diag x))
      (conjAdOn d.lie.toSubmodule _ fun _ => d.conj_mem_lie (d.diag t))
      (commute_conjAdOn (commute_diag_ambient h) _ _) =
      jacSoW h * jacS soSub_QV_inclStable h := by
  -- `Ad` on `so(W) × so(V)`
  let X (a : GSpin d.QW) : Module.End F ((soSub d.QW).toSubmodule × (soSub d.QV).toSubmodule) :=
    (conjAdOn (soSub d.QW).toSubmodule _ fun _ => conj_mem_soSub a).prodMap
      (conjAdOn (soSub d.QV).toSubmodule _ (soSub_QV_inclStable a))
  have hW := commute_conjAdOn (S := (soSub d.QW).toSubmodule) (h.map (GSpin d.QW).subtype)
    (fun _ => conj_mem_soSub x) (fun _ => conj_mem_soSub t)
  have hV := commute_conjAdOn (S := (soSub d.QV).toSubmodule)
    ((h.map d.incl).map (GSpin d.QV).subtype) (soSub_QV_inclStable x) (soSub_QV_inclStable t)
  have hX : Commute (X x) (X t) := LinearMap.ext fun Y =>
    Prod.ext (LinearMap.congr_fun hW.eq Y.1) (LinearMap.congr_fun hV.eq Y.2)
  let i : (soSub d.QW).toSubmodule × (soSub d.QV).toSubmodule →ₗ[F] d.lie.toSubmodule :=
    ((soSub d.QW).toSubmodule.subtype.prodMap (soSub d.QV).toSubmodule.subtype).codRestrict _
      fun Y => ⟨Y.1.2.1, Y.2.2.1⟩
  have hi : Function.Injective i := fun Y Z hYZ => by
    have e := congrArg Subtype.val hYZ
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  have hdisj := disjoint_ker_range_conjAdOn (isSS_diag_of_isSS d hs)
    fun X (hX : X ∈ d.lie.toSubmodule) => d.conj_mem_lie (d.diag x) hX
  have hinl : ∀ a Y, X a (LinearMap.inl F _ _ Y) = LinearMap.inl F _ _
      (conjAdOn (soSub d.QW).toSubmodule _ (fun _ => conj_mem_soSub a) Y) := fun a Y =>
    Prod.ext rfl (map_zero (conjAdOn (soSub d.QV).toSubmodule _ (soSub_QV_inclStable a)))
  rw [jacDet_eq_of_range_le hi hX _ (fun _ => rfl) (fun _ => rfl) (fun Y => ?_) hdisj]
  · exact jacDet_eq_mul_of_exact (i := LinearMap.inl F _ _) (p := LinearMap.snd F _ _)
      LinearMap.inl_injective .inl_snd LinearMap.snd_surjective hW hX hV
      (hinl x)
      (hinl t)
      (fun _ => rfl) (fun _ => rfl)
      (disjoint_ker_range_of_injective hi (LinearMap.ext fun _ => rfl) hdisj)
  · -- `tr(Ad(g) X − X) = 0`
    have htr : ∀ {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]
        {Q : QuadraticForm F V} (g : GSpin Q) {Z : CliffordAlgebra Q}, Z ∈ gspin Q →
        conjAd F (g : (CliffordAlgebra Q)ˣ) Z - Z ∈ soSub Q := fun {V} _ _ _ {Q} g {Z} hZ =>
      ⟨sub_mem (conj_mem_gspin Q g hZ) hZ, by
        rw [sub_eq_add_neg, ← neg_one_smul F Z, cliffTrace_add, cliffTrace_smul, conjAd_apply,
          cliffTrace_mul_mul_of_mul_eq_one Q Z (Units.inv_mul _)]
        ring⟩
    exact ⟨(⟨_, htr x Y.2.1⟩, ⟨_, htr (d.incl x) Y.2.2⟩), rfl⟩

/-- **`J(𝔥⁰) = J(so(W)) · J(𝔫)`** at diagonal elements, for
`𝔥⁰ = {(X, φ(X) + n) : X ∈ so(W), n ∈ 𝔫}`, `φ : C(W) → C(V)`. -/
theorem jacDet_of_mem_iff {𝔥 : Submodule F d.ambient}
    (h𝔥 : ∀ X, X ∈ 𝔥 ↔ X.1 ∈ soSub d.QW ∧
      X.2 - CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X.1 ∈
        flagUnipLie d.QV d.flag)
    (hx : ∀ X ∈ 𝔥, conjAd F ((d.diag x : ↥d.G) : d.ambientˣ) X ∈ 𝔥)
    (ht : ∀ X ∈ 𝔥, conjAd F ((d.diag t : ↥d.G) : d.ambientˣ) X ∈ 𝔥) :
    jacDet (conjAdOn 𝔥 _ hx) (conjAdOn 𝔥 _ ht) (commute_conjAdOn (commute_diag_ambient h) _ _) =
      jacSoW h * jacS flagUnipLie_inclStable h := by
  let i : (flagUnipLie d.QV d.flag).toSubmodule →ₗ[F] 𝔥 :=
    ((LinearMap.inr F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) ∘ₗ
      Submodule.subtype _).codRestrict _ fun n => (h𝔥 _).2 ⟨zero_mem _, by
        change (n : CliffordAlgebra d.QV) - CliffordAlgebra.map _ 0 ∈ _
        rw [map_zero, sub_zero]; exact n.2⟩
  let p : 𝔥 →ₗ[F] (soSub d.QW).toSubmodule :=
    ((LinearMap.fst F (CliffordAlgebra d.QW) (CliffordAlgebra d.QV)) ∘ₗ
      Submodule.subtype _).codRestrict _ fun X => ((h𝔥 _).1 X.2).1
  have hi0 : ∀ (a : GSpin d.QW) (n : CliffordAlgebra d.QV),
      conjAd F ((d.diag a : ↥d.G) : d.ambientˣ) ((0, n) : d.ambient) =
        (0, conjAd F ((d.incl a : GSpin d.QV) : (CliffordAlgebra d.QV)ˣ) n) := fun a n =>
    Prod.ext (map_zero (conjAd F (a : (CliffordAlgebra d.QW)ˣ))) rfl
  refine (jacDet_eq_mul_of_exact (i := i) (p := p) (fun n n' hn => ?_)
    (fun X => ⟨fun hX => ?_, ?_⟩) (fun Y => ?_) _ _ _ (fun n => Subtype.ext (hi0 x n))
    (fun n => Subtype.ext (hi0 t n)) (fun _ => rfl) (fun _ => rfl)
    (disjoint_ker_range_conjAdOn (isSS_diag_of_isSS d hs) _)).trans (mul_comm _ _)
  · exact Subtype.ext (congrArg (fun X : 𝔥 => (X : d.ambient).2) hn)
  · have hX1 : (X : d.ambient).1 = 0 := congrArg Subtype.val hX
    have hX2 := ((h𝔥 _).1 X.2).2
    rw [hX1, map_zero, sub_zero] at hX2
    exact ⟨⟨_, hX2⟩, Subtype.ext (Prod.ext hX1.symm rfl)⟩
  · rintro ⟨n, rfl⟩; rfl
  · exact ⟨⟨(Y, CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) Y),
      (h𝔥 _).2 ⟨Y.2, by rw [sub_self]; exact zero_mem _⟩⟩, rfl⟩

/-- **`η^G(diag t) = η^H(diag t)² · |det(1 − t)|_{W''_x}|`** for commuting
`x`, `t ∈ GSpin(W)(F)`, `x` semisimple, with `η^H` computed on
`𝔥⁰ = {(X, φ(X) + n) : X ∈ so(W), n ∈ 𝔫}`. -/
theorem descentJac_lie_diag_eq_sq_mul {𝔥 : LieSubalgebra F d.ambient}
    (h𝔥 : ∀ X, X ∈ 𝔥 ↔ X.1 ∈ soSub d.QW ∧
      X.2 - CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X.1 ∈
        flagUnipLie d.QV d.flag)
    (hx : ∀ X ∈ 𝔥.toSubmodule, conjAd F ((d.diag x : ↥d.G) : d.ambientˣ) X ∈ 𝔥.toSubmodule)
    (ht : ∀ X ∈ 𝔥.toSubmodule, conjAd F ((d.diag t : ↥d.G) : d.ambientˣ) X ∈ 𝔥.toSubmodule) :
    descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) ((d.diag t : ↥d.G) : d.ambientˣ) =
      descentJac 𝔥 ((d.diag x : ↥d.G) : d.ambientˣ) ((d.diag t : ↥d.G) : d.ambientˣ) ^ 2 *
        absF (d.jacW h) := by
  have hsV := isSS_incl d hs
  rw [descentJac_eq_absF_jacDet d.lie (commute_diag_ambient h)
      (fun _ => d.conj_mem_lie (d.diag x)) (fun _ => d.conj_mem_lie (d.diag t)),
    descentJac_eq_absF_jacDet 𝔥 (commute_diag_ambient h) hx ht, jacDet_lie h hs,
    jacDet_of_mem_iff h hs h𝔥 hx ht, jacS_soSub_QV h hsV, jacS_flagUnipLie h hsV, ← absF_pow,
    ← absF_mul]
  congr 1; ring

/-- **`Δ(t) = |det(1 − t)|_{W''_x}|`** for `t ∈ T_x(F)`, where the right side is nonzero. -/
theorem deltaGGP_eq_absF_jacW (ht : t ∈ d.torusOf x)
    (h0 : d.jacW h ≠ 0) : deltaGGP d t = absF (d.jacW h) := by
  have hneg : d.jacW h = (-1) ^ finrank F ↥(movedSub x) * LinearMap.det
      (((specP d.QW t : (Fin d.m → F) →ₗ[F] (Fin d.m → F)) - 1).restrict
        fun v _ => d.movedSub_le_of_mem_torusOf hs ht ⟨v, rfl⟩ :
        ↥(movedSub x) →ₗ[F] ↥(movedSub x)) := by
    rw [← LinearMap.det_smul, neg_one_smul]
    unfold jacW jacDet detOnRange
    exact congrArg LinearMap.det (LinearMap.ext fun v => Subtype.ext (neg_sub _ _).symm)
  rw [hneg, absF_mul, absF_eq_one_of_norm_eq_one (by simp), one_mul]
  exact d.deltaGGP_eq_absF_det_of_ne_zero hs ht _ (right_ne_zero_of_mul (hneg ▸ h0))

end Diag

/-! ### At elements of `H_x(F)` -/

section Contract

variable {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {d : GGPData F} {x : GSpin d.QW}

omit [IsUltrametricDist F] in
/-- If `Ad (1, S)` preserves `𝔰`, so does `Ad (1, S^k)`. -/
private theorem conjAd_inr_pow_mem {𝔰 : Submodule F d.ambient} {S : GSpin d.QV}
    (hS : ∀ X ∈ 𝔰, conjAd F ((d.inr S : ↥d.G) : d.ambientˣ) X ∈ 𝔰) (k : ℕ) :
    ∀ X ∈ 𝔰, conjAd F ((d.inr (S ^ k) : ↥d.G) : d.ambientˣ) X ∈ 𝔰 := by
  induction k with
  | zero => intro X hX; simpa [conjAd_apply] using hX
  | succ k ih =>
    intro X hX
    have := hS _ (ih X hX)
    rw [pow_succ', map_mul]
    simpa [conjAd_apply, mul_assoc] using this

/-- **Reduction to the diagonal**: for a Lie algebra `𝔰` stable under `Ad H(F)` and under
`Ad (1, T)` for the `T ∈ P_V` fixing `W`, `η^𝔰_{diag x}(y) = η^𝔰_{diag x}(diag(y_W))` for
`y ∈ H(F)` commuting with `diag x`. -/
theorem descentJac_eq_diag_fst (𝔰 : LieSubalgebra F d.ambient)
    (hH : ∀ g ∈ d.H, ∀ X ∈ 𝔰.toSubmodule, conjAd F (g : d.ambientˣ) X ∈ 𝔰.toSubmodule)
    (hT : ∀ T ∈ flagStab d.flag, (∀ w, specP d.QV T (QuadraticMap.Isometry.inl d.QW d.QZ w) =
      QuadraticMap.Isometry.inl d.QW d.QZ w) →
      ∀ X ∈ 𝔰.toSubmodule, conjAd F ((d.inr T : ↥d.G) : d.ambientˣ) X ∈ 𝔰.toSubmodule)
    {y : ↥d.G} (hy : y ∈ d.H) (hyx : y * d.diag x = d.diag x * y) :
    descentJac 𝔰 ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ) =
      descentJac 𝔰 ((d.diag x : ↥d.G) : d.ambientˣ) ((d.diag (d.fst y) : ↥d.G) : d.ambientˣ) := by
  -- a cocharacter `T` of the flag fixing `W` and contracting `N`
  obtain ⟨T, hTP, hTf, hTN⟩ := d.exists_cochar_specP_inl
  have hTc : ∀ a, T * d.incl a = d.incl a * T := fun a =>
    (GSpin.commute_map_of_specP_eq _ d.nondeg hTf a).eq
  have hTf' : T⁻¹ ∈ fixerOf d.QV (LinearMap.range (QuadraticMap.Isometry.inl d.QW d.QZ).toLinearMap)
    := inv_mem fun _ ⟨w, hw⟩ => hw ▸ hTf w
  -- `g_k = (1, T^k)` and `g_k⁻¹` preserve `𝔰` and commute with `diag x`
  set g : ℕ → ↥d.G := fun k => d.inr (T ^ k) with hg
  have hgs : ∀ k, ∀ X ∈ 𝔰.toSubmodule, conjAd F (g k : d.ambientˣ) X ∈ 𝔰.toSubmodule :=
    conjAd_inr_pow_mem (hT T hTP hTf)
  have hgs' : ∀ k, ∀ X ∈ 𝔰.toSubmodule, conjAd F (g k : d.ambientˣ)⁻¹ X ∈ 𝔰.toSubmodule :=
    fun k X hX => by
      have := conjAd_inr_pow_mem (hT T⁻¹ (inv_mem hTP) fun w => hTf' _ ⟨w, rfl⟩) k X hX
      rwa [inv_pow, map_inv] at this
  have hgx : ∀ k, g k * d.diag x = d.diag x * g k := fun k =>
    d.inr_mul_diag (fun a => ((show Commute T (d.incl a) from hTc a).pow_left k).eq) x
  have hamb : ∀ {u v : ↥d.G}, u * v = v * u →
      Commute (((u : d.ambientˣ)) : d.ambient) ((v : d.ambientˣ) : d.ambient) := fun e =>
    congrArg (fun u : ↥d.G => ((u : d.ambientˣ) : d.ambient)) e
  -- `η` is constant along `g_k y g_k⁻¹ → diag(y_W)`
  have hconst : ∀ k, descentJac 𝔰 ((d.diag x : ↥d.G) : d.ambientˣ)
      ((g k * y * (g k)⁻¹ : ↥d.G) : d.ambientˣ) =
      descentJac 𝔰 ((d.diag x : ↥d.G) : d.ambientˣ) (y : d.ambientˣ) := fun k =>
    descentJac_conj 𝔰 (hgs k) (hgs' k) (hamb (hgx k)) _
  -- on the elements `E` preserving `𝔰` and commuting with `diag x`, `η = |δ|` with `δ` continuous
  obtain ⟨δ, hδ, hJ⟩ := exists_continuous_descentJac_eq 𝔰 ((d.diag x : ↥d.G) : d.ambientˣ)
  let E := {u : d.ambientˣ // (∀ X ∈ 𝔰.toSubmodule, conjAd F u X ∈ 𝔰.toSubmodule) ∧
    Commute (u : d.ambient) (((d.diag x : ↥d.G) : d.ambientˣ) : d.ambient)}
  have hk : ∀ k, g k * y * (g k)⁻¹ ∈ d.H ∧
      (g k * y * (g k)⁻¹) * d.diag x = d.diag x * (g k * y * (g k)⁻¹) := fun k =>
    ⟨d.inr_conj_mem_H (pow_mem hTP k)
      (fun a => ((show Commute T (d.incl a) from hTc a).pow_left k).eq) hy,
      (((show Commute (g k) (d.diag x) from hgx k).mul_left hyx).mul_left
        (show Commute (g k) (d.diag x) from hgx k).inv_left).eq⟩
  -- `e k = g_k y g_k⁻¹` converges in `E` to `e₀ = diag(y_W)`
  have hyW : d.fst y * x = x * d.fst y := congrArg d.fst hyx
  let e : ℕ → E := fun k => ⟨_, hH _ (hk k).1, hamb (hk k).2⟩
  let e₀ : E := ⟨((d.diag (d.fst y) : ↥d.G) : d.ambientˣ), hH _ (d.diag_mem_H _),
    hamb (by rw [← map_mul, ← map_mul, hyW])⟩
  have he : Tendsto e atTop (𝓝 e₀) := tendsto_subtype_rng.2
    (((continuous_subtypeVal (p := (· ∈ d.G))).tendsto _).comp (d.tendsto_inr_pow_conj hTc hTN hy))
  -- so the constant value is the value at the limit
  have hlim := ((continuous_absF.comp hδ).tendsto e₀).comp he
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun k => ?_) (hlim.trans_eq ?_)
  · exact (hconst k).symm.trans (hJ (e k))
  · exact congrArg 𝓝 (hJ e₀).symm

end Contract

section Hx

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {d : GGPData F}
  {x : GSpin d.QW}

/-- `𝔥⁰` is stable under `Ad (1, T)` for `T ∈ P_V` fixing `W`. -/
theorem conjAd_inr_mem_lieHZero {T : GSpin d.QV} (hT : T ∈ flagStab d.flag)
    (hTf : ∀ w, specP d.QV T (QuadraticMap.Isometry.inl d.QW d.QZ w) =
      QuadraticMap.Isometry.inl d.QW d.QZ w) :
    ∀ X ∈ d.lieHZero.toSubmodule,
      conjAd F ((d.inr T : ↥d.G) : d.ambientˣ) X ∈ d.lieHZero.toSubmodule := by
  rintro X ⟨hX0, hXn⟩
  have h1 : (conjAd F ((d.inr T : ↥d.G) : d.ambientˣ) X).1 = X.1 := by
    change (1 : CliffordAlgebra d.QW) * X.1 * 1 = X.1
    rw [one_mul, mul_one]
  refine ⟨d.conj_mem_lie0 (d.inr T) hX0, ?_⟩
  rw [h1]
  have hc := commute_cliffordMap_of_specP_eq (QuadraticMap.Isometry.inl d.QW d.QZ) hTf X.1
  have e : conjAd F (T : (CliffordAlgebra d.QV)ˣ) X.2 - (d.diagLie X.1).2 =
      conjAd F (T : (CliffordAlgebra d.QV)ˣ) (X.2 - (d.diagLie X.1).2) := by
    rw [map_sub]
    congr 1
    change _ = (T : CliffordAlgebra d.QV) * CliffordAlgebra.map _ X.1 * _
    rw [hc.eq, mul_assoc, Units.mul_inv, mul_one]
    rfl
  exact e ▸ conj_mem_flagUnipLie hT hXn

/-- `(X_W, X_V) ∈ 𝔥⁰` iff `X_W ∈ so(W)` and `X_V − φ(X_W) ∈ 𝔫`. -/
theorem mem_lieHZero_iff (X : d.ambient) :
    X ∈ d.lieHZero ↔ X.1 ∈ soSub d.QW ∧
      X.2 - CliffordAlgebra.map (QuadraticMap.Isometry.inl d.QW d.QZ) X.1 ∈
        flagUnipLie d.QV d.flag := by
  refine ⟨fun hX => ⟨hX.1.1, hX.2⟩, fun hX => ⟨⟨hX.1, ?_⟩, hX.2⟩⟩
  have := add_mem hX.2.1 (map_mem_soSub d.nondeg (QuadraticMap.Isometry.inl d.QW d.QZ) hX.1)
  rwa [sub_add_cancel] at this

variable (hs : IsSS F ((x : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW))
include hs

/-- **`η^G_{diag x}(y) = η^{H̄}_{x̄}(y)² · |det(1 − y_W)|_{W''_x}|`** for `x` semisimple and
`y ∈ H(F)` commuting with `diag x`. -/
theorem descentJac_lie_eq_sq_mul (y : ↥(d.HxSub x)) (hyx : Commute x (d.fst ((y : ↥d.H) : ↥d.G))) :
    descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (d.hUnit y) =
      descentJac d.lieHZero ((d.diag x : ↥d.G) : d.ambientˣ) (d.hUnit y) ^ 2 *
        absF (d.jacW hyx) := by
  have hc : ((y : ↥d.H) : ↥d.G) * d.diag x = d.diag x * ((y : ↥d.H) : ↥d.G) :=
    congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 y.2)
  have hG := descentJac_eq_diag_fst d.lie (fun g _ _ => d.conj_mem_lie g)
    (fun T _ _ _ => d.conj_mem_lie (d.inr T)) (y : ↥d.H).2 hc
  have hH := descentJac_eq_diag_fst d.lieHZero (fun g hg => d.conjAd_mem_lieHZero ⟨g, hg⟩)
    (fun _ => conjAd_inr_mem_lieHZero) (y : ↥d.H).2 hc
  have hd := descentJac_lie_diag_eq_sq_mul hyx hs mem_lieHZero_iff
    (d.conjAd_mem_lieHZero (d.diagH x)) (d.conjAd_mem_lieHZero (d.diagH _))
  rw [← hG, ← hH] at hd
  exact hd

/-- **`η^G_{diag x}(y) = η^{H̄}_{x̄}(y)² · Δ(t)`** for `x` semisimple, `y ∈ H_x(F)` and
`t ∈ T_x(F)` with `y_W = t` on `W''_x`, where `η^G_{diag x}(y) ≠ 0`.  (The last condition excludes
`W''_t ⊊ W''_x`, where `Δ(t)` is a determinant on a smaller space than `W''_x`.) -/
theorem descentJac_lie_eq_sq_mul_deltaGGP (y : ↥(d.HxSub x)) {t : ↥(GSpin d.QW)}
    (ht : t ∈ d.torusOf x)
    (hyt : ∀ v ∈ movedSub x, specP d.QW (d.fst ((y : ↥d.H) : ↥d.G)) v = specP d.QW t v)
    (h0 : descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (d.hUnit y) ≠ 0) :
    descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (d.hUnit y) =
      descentJac d.lieHZero ((d.diag x : ↥d.G) : d.ambientˣ) (d.hUnit y) ^ 2 * deltaGGP d t := by
  have hxt : Commute x t := (Subgroup.mem_centralizer_singleton_iff.1 ht.1).symm
  have hy : Commute x (d.fst ((y : ↥d.H) : ↥d.G)) :=
    (congrArg (fun u : ↥d.H => d.fst (u : ↥d.G))
      (Subgroup.mem_centralizer_singleton_iff.1 y.2)).symm
  have hW : d.jacW hy = d.jacW hxt := by
    unfold jacW jacDet detOnRange
    exact congrArg LinearMap.det (LinearMap.ext fun v => Subtype.ext
      (congrArg ((v : Fin d.m → F) - ·) (hyt v v.2)))
  have e := descentJac_lie_eq_sq_mul hs y hy
  rw [hW] at e
  have hJ : d.jacW hxt ≠ 0 := fun hJ => h0 (by rw [e, hJ, absF_zero, mul_zero])
  rw [e, deltaGGP_eq_absF_jacW hxt hs ht hJ]

omit hs in
/-- `(ι(h') · diag(t))_W = t` on `W''_x`: `ι(h')_W` lies in `GSpin(W'_x)`. -/
theorem specP_fst_hxProd (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (h' : ↥(d.restrictFix x hxn).H) (t : ↥(d.torusOf x)) {v : Fin d.m → F}
    (hv : v ∈ movedSub x) :
    specP d.QW (d.fst ((d.hxProd hxn (h', t) : ↥d.H) : ↥d.G)) v = specP d.QW t v := by
  change specP d.QW (GSpin.map (d.fixIsoW x) (d.restrictFix x hxn).nondeg
    ((d.restrictFix x hxn).fst h') * (t : ↥(GSpin d.QW))) v = _
  rw [specP_mul_apply, specP_map_apply_of_orth _ _ _
    (d.polar_fixIsoW_movedSub (d.self_mem_torusOf x) (d.specP_mem_movedSub t.2 hv))]

/-- **`η^G_{diag x}(ι(h') diag(t)) = η^{H̄}_{x̄}(ι(h') diag(t))² · Δ(t)`** for `x` semisimple,
`h' ∈ H'_x(F)` and `t ∈ T_x(F)`, where `η^G ≠ 0` (Beuzart-Plessis, Astérisque 418, (11.2.5) and
(11.2.1), pp. 239–240). -/
theorem descentJac_lie_hxProd (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (h' : ↥(d.restrictFix x hxn).H) (t : ↥(d.torusOf x))
    (h0 : descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (d.hUnit (d.hxProd hxn (h', t))) ≠ 0) :
    descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (d.hUnit (d.hxProd hxn (h', t))) =
      descentJac d.lieHZero ((d.diag x : ↥d.G) : d.ambientˣ) (d.hUnit (d.hxProd hxn (h', t))) ^ 2 *
        deltaGGP d t :=
  descentJac_lie_eq_sq_mul_deltaGGP hs _ t.2 (fun _ => specP_fst_hxProd hxn h' t) h0

/-- **`η^G(y)^{1/2} = η^H(y) · Δ(t)^{1/2}`** for `y = ι(h') · diag(t)` as in
`descentJac_lie_hxProd`: the factor by which `(^{hg}f)_{x,Ω_x}` and
`η^H_x` differ in Beuzart-Plessis, Astérisque 418,
(11.6.3), p. 251. -/
theorem sqrt_descentJac_lie_hxProd (hxn : IsNondeg (d.QW.comp (fixedSub x).subtype))
    (h' : ↥(d.restrictFix x hxn).H) (t : ↥(d.torusOf x))
    (h0 : descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (d.hUnit (d.hxProd hxn (h', t))) ≠ 0) :
    √(descentJac d.lie ((d.diag x : ↥d.G) : d.ambientˣ) (d.hUnit (d.hxProd hxn (h', t)))) =
      descentJac d.lieHZero ((d.diag x : ↥d.G) : d.ambientˣ) (d.hUnit (d.hxProd hxn (h', t))) *
        √(deltaGGP d t) := by
  rw [descentJac_lie_hxProd hs hxn h' t h0, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (descentJac_nonneg _ _ _)]

end Hx

end GGPData

end GSpinGGP
