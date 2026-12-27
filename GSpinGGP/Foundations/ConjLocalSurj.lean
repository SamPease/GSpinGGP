/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.DescentJacobian

/-!
# Conjugation is locally onto where the descent Jacobian does not vanish

Let `H ⊆ Aˣ` and `𝔥 ⊆ A` correspond under the exponential near `0`, let `x ∈ Aˣ` and let `z ∈ H`
commute with `x`, with `η_x^H(z) = |det(1 − Ad z)|_{𝔥/𝔥_x}| ≠ 0` (`descentJac`).  Then every
`k ∈ H` near `z` is `e^Q (z e^Y) e^{−Q}` with `Q ∈ 𝔥` and `Y ∈ 𝔥_x` small
(`eventually_eq_expA_mul_expA_conj`; in the group: `eventually_eq_conj_of_descentJac_ne_zero`).  The
differential at `(0, 0)` of
`(Q, Y) ↦ e^Q z e^Y e^{−Q} z⁻¹` is `(Q, Y) ↦ (1 − Ad z) Q + Ad z Y`, which is onto `𝔥` exactly
when `1 − Ad z` is injective on `𝔥/𝔥_x`; this is the submersion behind the analytic isomorphism
`Ω_x ×^{Z_G(x)(F)} G(F) ≃ Ω_x^G` of Beuzart-Plessis, Astérisque 418, (3.2.3)–(3.2.4), p. 63.
-/

noncomputable section

open Topology Filter NormedSpace

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type*} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
  {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A]
  [IsModuleTopology F A]

local notation "VA" => (Fin (Module.finrank F A) → F)

omit [IsUltrametricDist F] [TopologicalSpace A] [IsModuleTopology F A] in
/-- **`1 − Ad z` on `𝔥 ⊕ 𝔥_x`-coordinates is injective when `η_x(z) ≠ 0`**: if `Q ∈ 𝔥` lies in a
complement of `𝔥_x`, `Y ∈ 𝔥_x` and `Q − z Q z⁻¹ + z Y z⁻¹ = 0`, then `Q = Y = 0`. -/
theorem eq_zero_of_sub_conj_add_conj_eq_zero {𝔥 : LieSubalgebra F A} {x z : Aˣ}
    (hzx : Commute (z : A) x)
    (hAd : ∀ X ∈ 𝔥.toSubmodule, conjAd F z X ∈ 𝔥.toSubmodule)
    (hη : descentJac 𝔥 x z ≠ 0) {Cq : Submodule F ↥𝔥.toSubmodule}
    (hCq : Disjoint Cq (lieCentralizerIn 𝔥 (x : A)))
    {q y : ↥𝔥.toSubmodule} (hq : q ∈ Cq) (hy : y ∈ lieCentralizerIn 𝔥 (x : A))
    (h : (q : A) - conjAd F z q + conjAd F z y = 0) : q = 0 ∧ y = 0 := by
  have hyx : (x : A) * y = y * x := mem_lieCentralizerIn.mp hy
  have hAdy : Commute (x : A) (conjAd F z y) := by
    rw [conjAd_apply]
    exact ((hzx.symm.mul_right hyx).mul_right (Commute.units_inv_right hzx.symm))
  have hq' : (q : A) - conjAd F z q = -conjAd F z y := eq_neg_of_add_eq_zero_left h
  have hqx : (x : A) * q = q * x := by
    refine ((descentJac_ne_zero_iff hAd hzx).mp hη) q q.property ?_
    have e : (q : A) - (z : A) * q * ((z⁻¹ : Aˣ) : A) = -conjAd F z y := hq'
    rw [e]
    exact (hAdy.neg_right).eq
  have hq0 : q = 0 :=
    (Submodule.disjoint_def.mp hCq) q hq (mem_lieCentralizerIn.mpr hqx)
  refine ⟨hq0, ?_⟩
  rw [hq0, ZeroMemClass.coe_zero, map_zero, sub_zero, zero_add] at h
  exact Subtype.ext ((conjAd F z).injective (h.trans (map_zero _).symm))

omit [IsUltrametricDist F] in
/-- The derivative at `0` of `w ↦ e^{a w} Z e^{b w} e^{−a w} Z⁻¹ e^{c w} − 1 + d w`, for `Z Z⁻¹ = 1`
in a Banach algebra where `exp` has positive radius. -/
private theorem exists_hasStrictFDerivAt_exp_conj_aux {E : Type*} [NormedRing E]
    [NormedAlgebra F E] [CompleteSpace E] (hr : 0 < (expSeries F E).radius)
    (a b c d : E →L[F] E) {Zc Zi : E} (hZ : Zc * Zi = 1) :
    ∃ D' : E →L[F] E, HasStrictFDerivAt
      (fun w => exp (a w) * Zc * exp (b w) * exp ((-a) w) * Zi * exp (c w) - 1 + d w) D' 0 ∧
      ∀ w, D' w = a w + Zc * b w * Zi - Zc * a w * Zi + c w + d w := by
  have hE : HasStrictFDerivAt (exp : E → E) (1 : E →L[F] E) 0 :=
    hasStrictFDerivAt_exp_zero_of_radius_pos hr
  have hcomp : ∀ f : E →L[F] E, HasStrictFDerivAt (fun w => exp (f w)) f 0 := by
    intro f
    have h0 : HasStrictFDerivAt (exp : E → E) (1 : E →L[F] E) (f 0) := by
      rw [map_zero]; exact hE
    convert h0.comp (0 : E) f.hasStrictFDerivAt using 1
    ext x; rfl
  have h := ((((((hcomp a).mul' (hasStrictFDerivAt_const Zc 0)).mul' (hcomp b)).mul'
    (hcomp (-a))).mul' (hasStrictFDerivAt_const Zi 0)).mul' (hcomp c)).sub_const 1 |>.add
      d.hasStrictFDerivAt
  refine ⟨_, h, fun w => ?_⟩
  simp only [Pi.mul_apply, map_zero, exp_zero, one_mul, mul_one, smul_zero, zero_add,
    MulOpposite.op_one, one_smul, add_apply, smul_apply, neg_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul]
  simp only [neg_zero, exp_zero, mul_one, hZ, one_mul]
  rw [add_mul, add_mul, mul_assoc (a w) Zc Zi, hZ, mul_one]
  noncomm_ring

variable (F) in
/-- **Conjugation is locally onto at points with `η ≠ 0`** (inverse function theorem). Let
`H ⊆ Aˣ` and `𝔥 ⊆ A` correspond under the exponential near `0`, `x ∈ Aˣ`, and `z ∈ H` commuting
with `x`, with `Ad z` preserving `𝔥` and `η_x^H(z) ≠ 0` (`descentJac`). Then for every
neighbourhood `U` of `0`, every `k ∈ H` near `z` is `e^Q (z e^Y) e^{−Q}` with `Q ∈ 𝔥 ∩ U` and
`Y ∈ 𝔥_x ∩ U`.  This is the openness of `(y, g) ↦ g⁻¹ y g` on `Ω_x × G(F)` behind
Beuzart-Plessis, Astérisque 418, (3.2.3)–(3.2.4), p. 63 (its Jacobian is `η_x^G`).

Proof: write `A = C ⊕ 𝔥_x ⊕ M` with `𝔥 = C ⊕ 𝔥_x`, and work in `End(F^d)` through `lmulPi`.
The map `w ↦ e^{a w} Z e^{b w} e^{−a w} Z⁻¹ e^{c w} − 1 + d w` (`a, b, c` the projections onto
`C, 𝔥_x, M`, `Z = lmulPi z`, `d = 1 − ℓ ℓ⁻¹`) has derivative
`w ↦ ℓ((1 − Ad z) πC v + Ad z π_x v + πM v) + d w`, `v = ℓ⁻¹ w`, which is onto by
`eq_zero_of_sub_conj_add_conj_eq_zero`.  So `k z⁻¹ = e^Q z e^Y e^{−Q} z⁻¹ e^m` with `m ∈ M`
small; `e^m ∈ H` forces `m ∈ 𝔥 ∩ M = 0`.  The binder `[IsUltrametricDist F]` comes from the
exponential `expA` it is stated with, not from the argument. -/
theorem eventually_eq_expA_mul_expA_conj {H : Subgroup Aˣ} {𝔥 : LieSubalgebra F A}
    (hexp : ∀ᶠ Y in 𝓝 (0 : A), Y ∈ 𝔥 → ∃ g ∈ H, (g : A) = expA F Y)
    (hlog : ∀ᶠ Y in 𝓝 (0 : A), ∀ g ∈ H, (g : A) = expA F Y → Y ∈ 𝔥)
    {x z : Aˣ} (hz : z ∈ H) (hzx : Commute (z : A) x)
    (hAd : ∀ X ∈ 𝔥.toSubmodule, conjAd F z X ∈ 𝔥.toSubmodule)
    (hη : descentJac 𝔥 x z ≠ 0) {U : Set A} (hU : U ∈ 𝓝 (0 : A)) :
    ∀ᶠ k in 𝓝 (z : A), ∀ g ∈ H, (g : A) = k →
      ∃ Q ∈ 𝔥, Q ∈ U ∧ ∃ Y ∈ 𝔥, (x : A) * Y = Y * x ∧ Y ∈ U ∧
        k = expA F Q * ((z : A) * expA F Y) * expA F (-Q) := by
  let _ := isTopologicalRing_of_moduleTopology F A
  have _ := t2Space_of_moduleTopology F A
  -- linear algebra: `A = C ⊕ 𝔥_x ⊕ M`
  set N := lieCentralizerIn 𝔥 (x : A) with hN
  obtain ⟨Cq, hNC⟩ := Submodule.exists_isCompl N
  have hCN : IsCompl Cq N := hNC.symm
  obtain ⟨M, hM⟩ := Submodule.exists_isCompl 𝔥.toSubmodule
  let e : A →ₗ[F] ↥𝔥.toSubmodule := 𝔥.toSubmodule.projectionOnto M hM
  let πQ : A →ₗ[F] A := 𝔥.toSubmodule.subtype ∘ₗ Cq.projection N hCN ∘ₗ e
  let πY : A →ₗ[F] A := 𝔥.toSubmodule.subtype ∘ₗ N.projection Cq hNC ∘ₗ e
  let πM : A →ₗ[F] A := M.projection 𝔥.toSubmodule hM.symm
  have hsum : ∀ w : A, πQ w + πY w + πM w = w := by
    intro w
    have h1 := Submodule.projection_add_projection_eq_self hCN (e w)
    have h1' : πQ w + πY w = ((e w : ↥𝔥.toSubmodule) : A) := by
      change ((Cq.projection N hCN (e w) : ↥𝔥.toSubmodule) : A) +
        ((N.projection Cq hNC (e w) : ↥𝔥.toSubmodule) : A) = ((e w : ↥𝔥.toSubmodule) : A)
      exact congrArg Subtype.val h1
    rw [h1']
    exact Submodule.projection_add_projection_eq_self hM w
  have hπQ𝔥 : ∀ w, πQ w ∈ 𝔥 := fun w => (Cq.projection N hCN (e w)).property
  have hπY𝔥 : ∀ w, πY w ∈ 𝔥 := fun w => (N.projection Cq hNC (e w)).property
  have hπYx : ∀ w, (x : A) * πY w = πY w * x := fun w =>
    mem_lieCentralizerIn.mp (Submodule.projection_apply_mem _ _)
  have hπMM : ∀ w, πM w ∈ M := fun w => Submodule.projection_apply_mem _ _
  -- the linear map `v ↦ (1 − Ad z) πQ v + Ad z πY v + πM v` is bijective
  let Ad : A →ₗ[F] A := (conjAd F z).toLinearMap
  let L : A →ₗ[F] A := πQ - Ad ∘ₗ πQ + Ad ∘ₗ πY + πM
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : (πQ v - conjAd F z (πQ v) + conjAd F z (πY v)) + πM v = 0 := hv
    have h𝔥 : πQ v - conjAd F z (πQ v) + conjAd F z (πY v) ∈ 𝔥.toSubmodule :=
      add_mem (sub_mem (hπQ𝔥 v) (hAd _ (hπQ𝔥 v))) (hAd _ (hπY𝔥 v))
    have hm0 : πM v = 0 := by
      have hneg : πM v = -(πQ v - conjAd F z (πQ v) + conjAd F z (πY v)) :=
        eq_neg_of_add_eq_zero_right hv'
      refine (Submodule.disjoint_def.mp hM.disjoint) _ ?_ (hπMM v)
      rw [hneg]
      exact neg_mem h𝔥
    rw [hm0, add_zero] at hv'
    obtain ⟨hq0, hy0⟩ := eq_zero_of_sub_conj_add_conj_eq_zero hzx hAd hη hCN.disjoint
      (Submodule.projection_apply_mem _ _) (Submodule.projection_apply_mem _ _) hv'
    have hq0' : πQ v = 0 := by
      exact congrArg Subtype.val hq0
    have hy0' : πY v = 0 := by
      exact congrArg Subtype.val hy0
    rw [← hsum v, hq0', hy0', hm0, add_zero, add_zero]
  have hLsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hLinj
  -- the map in `End(F^d)`
  let ℓL : A →L[F] (VA →L[F] VA) := ⟨lmulPiₗ F, continuous_lmulPi F⟩
  let cl : (A →ₗ[F] A) → (A →L[F] A) := fun f => ⟨f, IsModuleTopology.continuous_of_linearMap f⟩
  let a : (VA →L[F] VA) →L[F] (VA →L[F] VA) := ℓL ∘L cl πQ ∘L lmulPiInv F
  let b : (VA →L[F] VA) →L[F] (VA →L[F] VA) := ℓL ∘L cl πY ∘L lmulPiInv F
  let c : (VA →L[F] VA) →L[F] (VA →L[F] VA) := ℓL ∘L cl πM ∘L lmulPiInv F
  let d : (VA →L[F] VA) →L[F] (VA →L[F] VA) := 1 - ℓL ∘L lmulPiInv F
  let Zc : VA →L[F] VA := lmulPi F (z : A)
  let Zi : VA →L[F] VA := lmulPi F ((z⁻¹ : Aˣ) : A)
  have hZ : Zc * Zi = 1 := by
    rw [← lmulPi_mul, Units.mul_inv, lmulPi_one]
  let Θ : (VA →L[F] VA) → (VA →L[F] VA) := fun w =>
    exp (a w) * Zc * exp (b w) * exp ((-a) w) * Zi * exp (c w) - 1 + d w
  let D : (VA →L[F] VA) →L[F] (VA →L[F] VA) := ℓL ∘L cl L ∘L lmulPiInv F + d
  have hD : ∀ w, D w = a w + Zc * b w * Zi - Zc * a w * Zi + c w + d w := by
    intro w
    change ℓL (L (lmulPiInv F w)) + d w = _
    have e1 : ℓL (L (lmulPiInv F w)) = lmulPi F (πQ (lmulPiInv F w)) -
        lmulPi F (conjAd F z (πQ (lmulPiInv F w))) +
        lmulPi F (conjAd F z (πY (lmulPiInv F w))) + lmulPi F (πM (lmulPiInv F w)) := by
      change lmulPiₗ F (L (lmulPiInv F w)) = _
      simp only [L, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add,
        map_sub]
      rfl
    have e2 : ∀ u : A, lmulPi F (conjAd F z u) = Zc * lmulPi F u * Zi := fun u => by
      rw [conjAd_apply, lmulPi_mul, lmulPi_mul]
    rw [e1, e2, e2]
    change _ = lmulPi F (πQ (lmulPiInv F w)) + Zc * lmulPi F (πY (lmulPiInv F w)) * Zi -
      Zc * lmulPi F (πQ (lmulPiInv F w)) * Zi + lmulPi F (πM (lmulPiInv F w)) + d w
    abel
  have hΘ : HasStrictFDerivAt Θ D 0 := by
    obtain ⟨D', hD', hD'w⟩ := exists_hasStrictFDerivAt_exp_conj_aux
      (expSeries_radius_pos_of_pAdic F (VA →L[F] VA)) a b c d hZ
    refine hD'.congr_fderiv ?_
    ext1 w
    rw [hD'w, hD]
  have hDsurj : LinearMap.range (D : (VA →L[F] VA) →ₗ[F] (VA →L[F] VA)) = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun t => ?_
    obtain ⟨v, hv⟩ := hLsurj (lmulPiInv F t)
    have hd0 : ∀ s, lmulPiInv F (d s) = 0 := fun s => by
      change lmulPiInv F (s - lmulPi F (lmulPiInv F s)) = 0
      rw [map_sub, lmulPiInv_lmulPi, sub_self]
    refine ⟨lmulPi F v + d t, ?_⟩
    have hinv : lmulPiInv F (lmulPi F v + d t) = v := by
      rw [map_add, lmulPiInv_lmulPi, hd0, add_zero]
    change ℓL (L (lmulPiInv F (lmulPi F v + d t))) + d (lmulPi F v + d t) = t
    rw [hinv, hv]
    change lmulPi F (lmulPiInv F t) + ((lmulPi F v + d t) -
      lmulPi F (lmulPiInv F (lmulPi F v + d t))) = t
    rw [hinv]
    change lmulPi F (lmulPiInv F t) + (lmulPi F v + (t - lmulPi F (lmulPiInv F t)) -
      lmulPi F v) = t
    abel
  have hmap := hΘ.map_nhds_eq_of_surj hDsurj
  have hΘ0 : Θ 0 = 0 := by
    simp only [Θ, map_zero, exp_zero, mul_one, one_mul, hZ, sub_self, add_zero]
  -- neighbourhoods
  obtain ⟨Ua, hUa, hUaneg, haux⟩ := expA_aux F (A := A)
  obtain ⟨Ue, hUe, hexp'⟩ := hexp.exists_mem
  obtain ⟨Ul, hUl, hlog'⟩ := hlog.exists_mem
  have hπ : ∀ (f : A →ₗ[F] A) (S : Set A), S ∈ 𝓝 (0 : A) → f ⁻¹' S ∈ 𝓝 (0 : A) :=
    fun f S hS => (IsModuleTopology.continuous_of_linearMap f).continuousAt.preimage_mem_nhds
      (by rwa [map_zero])
  have hneg : (fun Y : A => -Y) ⁻¹' Ue ∈ 𝓝 (0 : A) :=
    continuous_neg.continuousAt.preimage_mem_nhds (by rwa [neg_zero])
  set WA : Set A := πQ ⁻¹' (U ∩ Ua ∩ Ue ∩ (fun Y : A => -Y) ⁻¹' Ue) ∩
    πY ⁻¹' (U ∩ Ua ∩ Ue) ∩ πM ⁻¹' (Ua ∩ Ul) with hWA
  have hWAn : WA ∈ 𝓝 (0 : A) :=
    inter_mem (inter_mem (hπ _ _ (inter_mem (inter_mem (inter_mem hU hUa) hUe) hneg))
      (hπ _ _ (inter_mem (inter_mem hU hUa) hUe))) (hπ _ _ (inter_mem hUa hUl))
  set Nn : Set (VA →L[F] VA) := lmulPiInv F ⁻¹' WA with hNn
  have hNnn : Nn ∈ 𝓝 (0 : VA →L[F] VA) :=
    (lmulPiInv F).continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  have himg : Θ '' Nn ∈ 𝓝 (0 : VA →L[F] VA) := by
    have := image_mem_map (m := Θ) hNnn
    rwa [hmap, hΘ0] at this
  have hk : ∀ᶠ k in 𝓝 (z : A), ℓL (k * ((z⁻¹ : Aˣ) : A)) - 1 ∈ Θ '' Nn := by
    have hc : ContinuousAt (fun k : A => ℓL (k * ((z⁻¹ : Aˣ) : A)) - 1) (z : A) :=
      ((ℓL.continuous.comp (continuous_id.mul continuous_const)).sub
        continuous_const).continuousAt
    refine hc.preimage_mem_nhds ?_
    change Θ '' Nn ∈ 𝓝 (lmulPi F ((z : A) * ((z⁻¹ : Aˣ) : A)) - 1)
    rw [Units.mul_inv, lmulPi_one, sub_self]
    exact himg
  filter_upwards [hk] with k hk g hg hgk
  obtain ⟨w, hwN, hw⟩ := hk
  obtain ⟨⟨⟨⟨⟨hQU, hQa⟩, hQe⟩, hQn⟩, ⟨⟨hYU, hYa⟩, hYe⟩⟩, ⟨hma, hml⟩⟩ := hwN
  set v := lmulPiInv F w with hv
  set Q := πQ v with hQ
  set Y := πY v with hY
  set m := πM v with hm
  have hQa' : -Q ∈ Ua := hUaneg _ hQa
  have heq : expA F Q * (z : A) * expA F Y * expA F (-Q) * ((z⁻¹ : Aˣ) : A) * expA F m =
      k * ((z⁻¹ : Aˣ) : A) := by
    have hd0 : lmulPiInv F (d w) = 0 := by
      change lmulPiInv F (w - lmulPi F (lmulPiInv F w)) = 0
      rw [map_sub, lmulPiInv_lmulPi, sub_self]
    have ha : a w = lmulPi F Q := rfl
    have hb : b w = lmulPi F Y := rfl
    have hna : (-a) w = lmulPi F (-Q) := by
      change -(lmulPi F Q) = lmulPi F (-Q)
      exact ((lmulPiₗ F).map_neg Q).symm
    have hc : c w = lmulPi F m := rfl
    have h1 : lmulPi F (expA F Q * (z : A) * expA F Y * expA F (-Q) * ((z⁻¹ : Aˣ) : A) *
        expA F m) + d w = lmulPi F (k * ((z⁻¹ : Aˣ) : A)) := by
      simp only [lmulPi_mul]
      rw [(haux _ hQa).2.2, (haux _ hYa).2.2, (haux _ hQa').2.2, (haux _ hma).2.2, ← ha, ← hb,
        ← hna, ← hc]
      have h2 : Θ w = ℓL (k * ((z⁻¹ : Aˣ) : A)) - 1 := hw
      have h3 := congrArg (· + 1) h2
      simp only [Θ, sub_add_cancel] at h3
      change exp (a w) * Zc * exp (b w) * exp ((-a) w) * Zi * exp (c w) + d w =
        lmulPi F k * lmulPi F ((z⁻¹ : Aˣ) : A)
      rw [← lmulPi_mul]
      change _ = ℓL (k * ((z⁻¹ : Aˣ) : A))
      rw [← h3]; abel
    have h2 := congrArg (lmulPiInv F) h1
    rwa [map_add, lmulPiInv_lmulPi, lmulPiInv_lmulPi, hd0, add_zero] at h2
  have hQ𝔥 : Q ∈ 𝔥 := hπQ𝔥 v
  have hY𝔥 : Y ∈ 𝔥 := hπY𝔥 v
  obtain ⟨gQ, hgQ, hgQe⟩ := hexp' _ hQe hQ𝔥
  obtain ⟨gQ', hgQ', hgQ'e⟩ := hexp' _ hQn (neg_mem hQ𝔥)
  obtain ⟨gY, hgY, hgYe⟩ := hexp' _ hYe hY𝔥
  set P : Aˣ := gQ * z * gY * gQ' * z⁻¹ with hP
  have hPH : P ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hgQ hz) hgY) hgQ') (H.inv_mem hz)
  have hm𝔥 : m ∈ 𝔥 := by
    refine hlog' _ hml (P⁻¹ * g * z⁻¹) (H.mul_mem (H.mul_mem (H.inv_mem hPH) hg) (H.inv_mem hz))
      ?_
    have hPv : (P : A) * expA F m = (g : A) * ((z⁻¹ : Aˣ) : A) := by
      rw [hgk, ← heq, hP]
      simp only [Units.val_mul, hgQe, hgQ'e, hgYe]
    have he : expA F m = ((P⁻¹ : Aˣ) : A) * ((g : A) * ((z⁻¹ : Aˣ) : A)) := by
      rw [← hPv, ← mul_assoc, Units.inv_mul, one_mul]
    rw [he, Units.val_mul, Units.val_mul, mul_assoc]
  have hm0 : m = 0 := (Submodule.disjoint_def.mp hM.disjoint) m hm𝔥 (hπMM v)
  refine ⟨Q, hQ𝔥, hQU, Y, hY𝔥, hπYx v, hYU, ?_⟩
  rw [hm0, expA_zero_eq_one, mul_one] at heq
  have := congrArg (· * (z : A)) heq
  simp only [mul_assoc, Units.inv_mul, mul_one] at this
  rw [← this]
  simp only [mul_assoc]

/-- **Conjugation is locally onto at points with `η ≠ 0`, in the group** (the form of
`eventually_eq_expA_mul_expA_conj` with `e^Q`, `z e^Y` lifted to `H`): every `g ∈ H` near `y₀` is
`h y h⁻¹` with `h ∈ H` in a prescribed neighbourhood `V` of `1` and `y ∈ H` commuting with `s`, in a
prescribed neighbourhood `O` of `y₀`. -/
theorem eventually_eq_conj_of_descentJac_ne_zero {H : Subgroup Aˣ} {𝔥 : LieSubalgebra F A}
    (hexp : ∀ᶠ Y in 𝓝 (0 : A), Y ∈ 𝔥 → ∃ g ∈ H, (g : A) = expA F Y)
    (hlog : ∀ᶠ Y in 𝓝 (0 : A), ∀ g ∈ H, (g : A) = expA F Y → Y ∈ 𝔥)
    {s y₀ : Aˣ} (hy₀ : y₀ ∈ H) (hys : Commute (y₀ : A) s)
    (hAd : ∀ X ∈ 𝔥.toSubmodule, conjAd F y₀ X ∈ 𝔥.toSubmodule) (hη : descentJac 𝔥 s y₀ ≠ 0)
    {O V : Set A} (hO : O ∈ 𝓝 (y₀ : A)) (hV : V ∈ 𝓝 (1 : A)) :
    ∀ᶠ k in 𝓝 (y₀ : A), ∀ g ∈ H, (g : A) = k → ∃ h ∈ H, (h : A) ∈ V ∧
      ∃ y ∈ H, Commute (y : A) s ∧ (y : A) ∈ O ∧ g = h * y * h⁻¹ := by
  have := isTopologicalRing_of_moduleTopology F A
  have hc : ContinuousAt (expA F : A → A) 0 := continuousAt_expA_at_zero (F := F)
  have hUV : ∀ᶠ Y in 𝓝 (0 : A), expA F Y ∈ V :=
    hc.preimage_mem_nhds (by rwa [expA_zero_eq_one])
  have hUO : ∀ᶠ Y in 𝓝 (0 : A), (y₀ : A) * expA F Y ∈ O :=
    (continuousAt_const.mul hc).preimage_mem_nhds (by simpa [expA_zero_eq_one] using hO)
  obtain ⟨Ui, hUi, hinv⟩ := expA_mul_expA_neg F (A := A)
  filter_upwards [eventually_eq_expA_mul_expA_conj F hexp hlog hy₀ hys hAd hη
    (inter_mem (inter_mem (inter_mem hexp hUi) hUV) hUO)] with k hk g hg hgk
  obtain ⟨Q, hQ, ⟨⟨⟨hQe, hQi⟩, hQV⟩, -⟩, Y, hY, hYs, ⟨⟨⟨hYe, -⟩, -⟩, hYO⟩, e⟩ := hk g hg hgk
  obtain ⟨h, hh, hhQ⟩ := hQe hQ
  obtain ⟨y, hy, hyY⟩ := hYe hY
  have hi : ((h⁻¹ : Aˣ) : A) = expA F (-Q) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hhQ]; exact hinv Q hQi)
  refine ⟨h, hh, by rwa [hhQ], y₀ * y, H.mul_mem hy₀ hy, ?_, by rwa [Units.val_mul, hyY], ?_⟩
  · rw [Units.val_mul, hyY]
    exact hys.mul_left (commute_expA_of_commute (F := F) (show Commute (s : A) Y from hYs)).symm
  · exact Units.ext (by simp only [Units.val_mul, hhQ, hyY, hi, hgk, e])

variable (F) in
/-- **`Ad H` preserves `𝔥`** when `H ⊆ Aˣ` and `𝔥 ⊆ A` correspond under the exponential near `0`
(the hypotheses `hexp`, `hlog` of `eventually_eq_expA_mul_expA_conj`): for `X ∈ 𝔥`, `z ∈ H` and
`0 < |c| < 1`, `e^{c^k X} ∈ H` for `k` large, so `e^{z (c^k X) z⁻¹} = z e^{c^k X} z⁻¹ ∈ H` with
`z (c^k X) z⁻¹` small, whence `c^k (z X z⁻¹) ∈ 𝔥`. -/
theorem conj_mem_of_eventually_expA {H : Subgroup Aˣ} {𝔥 : Submodule F A}
    (hexp : ∀ᶠ Y in 𝓝 (0 : A), Y ∈ 𝔥 → ∃ g ∈ H, (g : A) = expA F Y)
    (hlog : ∀ᶠ Y in 𝓝 (0 : A), ∀ g ∈ H, (g : A) = expA F Y → Y ∈ 𝔥)
    {z : Aˣ} (hz : z ∈ H) {X : A} (hX : X ∈ 𝔥) : (z : A) * X * ((z⁻¹ : Aˣ) : A) ∈ 𝔥 := by
  have := IsModuleTopology.toContinuousSMul F A
  obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one F
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  have ht : Tendsto (fun k : ℕ => c ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc1
  have h1 : Tendsto (fun k : ℕ => c ^ k • X) atTop (𝓝 0) := by
    simpa using ht.smul_const X
  have h2 : Tendsto (fun k : ℕ => c ^ k • ((z : A) * X * ((z⁻¹ : Aˣ) : A))) atTop (𝓝 0) := by
    simpa using ht.smul_const ((z : A) * X * ((z⁻¹ : Aˣ) : A))
  obtain ⟨k, hk1, hk2⟩ := ((h1.eventually hexp).and (h2.eventually hlog)).exists
  obtain ⟨g, hg, hgX⟩ := hk1 (𝔥.smul_mem _ hX)
  have hval : ((z * g * z⁻¹ : Aˣ) : A) =
      expA F (c ^ k • ((z : A) * X * ((z⁻¹ : Aˣ) : A))) := by
    rw [show c ^ k • ((z : A) * X * ((z⁻¹ : Aˣ) : A)) =
        (z : A) * (c ^ k • X) * ((z⁻¹ : Aˣ) : A) by rw [mul_smul_comm, smul_mul_assoc],
      expA_units_conj, ← hgX, Units.val_mul, Units.val_mul]
  have hmem := 𝔥.smul_mem (c ^ k)⁻¹ (hk2 _ (H.mul_mem (H.mul_mem hz hg) (H.inv_mem hz)) hval)
  rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hc), one_smul] at hmem

end GSpinGGP
