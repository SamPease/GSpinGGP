/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Foundations.CharpolyLimit
import GSpinGGP.Foundations.CharpolyScale
import GSpinGGP.Foundations.JordanAlgebra

/-!
# The Lie-algebra Weyl discriminant along a ray

For a Lie subalgebra `𝔤` of a finite-dimensional `F`-algebra (`F` `p`-adic), `X ∈ 𝔤` semisimple and
`Y ∈ 𝔤_X` semisimple, `D^𝔤(X + cY) = D^𝔤(X) |c|^{δ} D^{𝔤_X}(Y)` for small `c ≠ 0`, with
`δ = dim 𝔤_X − dim 𝔤_{X,Y}` (`eventually_weylDiscLie_add_smul`; elementary, from the
eigenvalues of `ad(X + cY)`; cf. the factor `η^G_X` of BP Astérisque 418, §3.2, p. 62). This is `eventually_absF_trailingCoeff_charpoly`
with `S = ad X`, `D = −ad Y` and `N_c = ad(X + cY)` on `𝔤`.
-/

noncomputable section

open Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- `|trail charpoly(−f)|_F = |trail charpoly f|_F`. -/
theorem absF_trailingCoeff_charpoly_neg {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : Module.End F V) :
    absF (-f).charpoly.trailingCoeff = absF f.charpoly.trailingCoeff := by
  have h := LinearMap.trailingCoeff_charpoly_smul f (c := (-1 : F)) (by norm_num)
  rw [neg_one_smul] at h
  rw [h, absF_neg_one_pow_mul]

set_option linter.unusedSectionVars false

section AdOn

variable {A : Type*} [Ring A] [Algebra F A]

/-- `ad Z` on `𝔤`, for `Z ∈ 𝔤`. -/
def adOn (𝔤 : LieSubalgebra F A) {Z : A} (hZ : Z ∈ 𝔤) : Module.End F 𝔤.toSubmodule :=
  (LinearMap.mulLeft F Z - LinearMap.mulRight F Z).restrict fun W hW => by
    simpa [Ring.lie_def] using 𝔤.lie_mem hZ hW

theorem coe_adOn (𝔤 : LieSubalgebra F A) {Z : A} (hZ : Z ∈ 𝔤) (v : 𝔤.toSubmodule) :
    ((adOn 𝔤 hZ v : 𝔤.toSubmodule) : A) = Z * v - v * Z := rfl

/-- `D^𝔤(Z) = |trailing coefficient of charpoly(ad Z on 𝔤)|_F` for `Z ∈ 𝔤`. -/
theorem weylDiscLie_eq_adOn [Module.Finite F A] (𝔤 : LieSubalgebra F A) {Z : A} (hZ : Z ∈ 𝔤) :
    weylDiscLie 𝔤 Z = absF (adOn 𝔤 hZ).charpoly.trailingCoeff := by
  have h : ∀ W ∈ 𝔤.toSubmodule,
      (LinearMap.mulLeft F Z - LinearMap.mulRight F Z) W ∈ 𝔤.toSubmodule := fun W hW => by
    simpa [Ring.lie_def] using 𝔤.lie_mem hZ hW
  rw [weylDiscLie, dite_eq_left_of_eq_true (eq_true h)]
  rfl

end AdOn

variable {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [TopologicalSpace A]
  [IsModuleTopology F A]

/-- `ad Z` is semisimple on `𝔤` for `Z ∈ 𝔤` with `L_Z` semisimple. -/
private theorem isSemisimple_adOn (𝔤 : LieSubalgebra F A) {Z : A} (hZ : Z ∈ 𝔤) (hs : IsSS F Z) :
    (adOn 𝔤 hZ).IsSemisimple := by
  have hAd : Module.End.IsSemisimple (LinearMap.mulLeft F Z - LinearMap.mulRight F Z) := by
    have := LieAlgebra.ad_isSemisimple_of_isSemisimple_mulLeft (F := F) (A := A) hs
    rwa [LieAlgebra.ad_eq_lmul_left_sub_lmul_right] at this
  exact hAd.restrict _

/-- **`D^𝔤(X + cY) = D^𝔤(X) |c|^{δ} D^{𝔤_X}(Y)` for small `c ≠ 0`** (elementary, from the eigenvalues of
`ad(X + cY)`; cf. the factor `η^G_X` of BP Astérisque 418, §3.2, p. 62), for `X ∈ 𝔤` semisimple and `Y ∈ 𝔤_X` semisimple, with
`δ = dim 𝔤_X − dim 𝔤_{X,Y}`. -/
theorem eventually_weylDiscLie_add_smul (𝔤 : LieSubalgebra F A) {X Y : A} (hX : X ∈ 𝔤)
    (hXs : IsSS F X) (hY : Y ∈ lieCentralizer 𝔤 X) (hYs : IsSS F Y) :
    ∀ᶠ c in 𝓝[≠] (0 : F), weylDiscLie 𝔤 (X + c • Y) = weylDiscLie 𝔤 X *
      absF c ^ (Module.finrank F ↥(lieCentralizer 𝔤 X) -
        Module.finrank F ↥(lieCentralizer (lieCentralizer 𝔤 X) Y)) *
      weylDiscLie (lieCentralizer 𝔤 X) Y := by
  classical
  obtain ⟨hY𝔤, hYX⟩ := mem_lieCentralizer.mp hY
  have hXY : Commute X Y := hYX
  set V := 𝔤.toSubmodule
  set S := adOn 𝔤 hX with hSdef
  set D := -adOn 𝔤 hY𝔤 with hDdef
  have hcY : ∀ c : F, X + c • Y ∈ 𝔤 := fun c => 𝔤.add_mem hX (𝔤.smul_mem c hY𝔤)
  set N : F → Module.End F V := fun c => adOn 𝔤 (hcY c) with hNdef
  have hS : S.IsSemisimple := isSemisimple_adOn 𝔤 hX hXs
  have hD : D.IsSemisimple := by
    rw [hDdef, Module.End.isSemisimple_neg]; exact isSemisimple_adOn 𝔤 hY𝔤 hYs
  have hNv : ∀ c (v : V), ((N c v : V) : A) = ((S v : V) : A) - c • ((D v : V) : A) := by
    intro c v
    change (X + c • Y) * (v : A) - v * (X + c • Y) = (X * v - v * X) - c • (-(Y * v - v * Y))
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_neg, smul_sub]
    abel
  have hNeq : ∀ c, N c = S - c • D := fun c => LinearMap.ext fun v => Subtype.ext (by
    rw [hNv]; rfl)
  -- `ad X` and `ad Y` commute
  have hSD : Commute S D := by
    refine Commute.neg_right ?_
    refine LinearMap.ext fun v => Subtype.ext ?_
    have e : X * Y = Y * X := hXY.eq
    change X * (Y * (v : A) - v * Y) - (Y * v - v * Y) * X =
      Y * (X * (v : A) - v * X) - (X * v - v * X) * Y
    calc X * (Y * (v : A) - v * Y) - (Y * v - v * Y) * X =
          X * Y * v - X * v * Y - Y * v * X + v * (Y * X) := by noncomm_ring
      _ = Y * X * v - X * v * Y - Y * v * X + v * (X * Y) := by rw [e]
      _ = Y * (X * (v : A) - v * X) - (X * v - v * X) * Y := by noncomm_ring
  have hNS : ∀ c, Commute (N c) S := fun c => by
    rw [hNeq]; exact (Commute.refl S).sub_left (hSD.symm.smul_left c)
  have hND : ∀ c, Commute (N c) D := fun c => by
    rw [hNeq]; exact hSD.sub_left ((Commute.refl D).smul_left c)
  have hK : ∀ c (v : V), S v = 0 → D v = 0 → N c v = 0 := fun c v h1 h2 => by
    rw [hNeq, LinearMap.sub_apply, LinearMap.smul_apply, h1, h2, smul_zero, sub_zero]
  have hcont : Continuous (fun c : F => c) := continuous_id
  have hlim : ∀ v, Tendsto (fun c => V.subtype (N c v)) (𝓝[≠] 0) (𝓝 (V.subtype (S v))) := by
    intro v
    have := IsModuleTopology.toContinuousSMul F A
    have := isTopologicalRing_of_moduleTopology F A
    have h : Tendsto (fun c : F => ((S v : V) : A) - c • ((D v : V) : A)) (𝓝 0)
        (𝓝 (((S v : V) : A) - (0 : F) • ((D v : V) : A))) :=
      (tendsto_const_nhds.sub (hcont.tendsto 0 |>.smul tendsto_const_nhds))
    rw [zero_smul, sub_zero] at h
    exact (h.mono_left nhdsWithin_le_nhds).congr fun c => by
      rw [Submodule.subtype_apply, hNv]
  have hder : ∀ v, S v = 0 →
      Tendsto (fun c => V.subtype (c⁻¹ • N c v)) (𝓝[≠] 0) (𝓝 (V.subtype (-D v))) := by
    intro v hv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [hNeq, LinearMap.sub_apply, hv, zero_sub, LinearMap.smul_apply, smul_neg, smul_smul,
      inv_mul_cancel₀ hc]
    simp
  have hDK : ∀ v ∈ LinearMap.ker S, D v ∈ LinearMap.ker S := fun v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← mul_apply_eq_comp, hSD.eq, mul_apply_eq_comp, hv, map_zero]
  have hmain := eventually_absF_trailingCoeff_charpoly V.subtype V.injective_subtype hS hD N
    (Eventually.of_forall hNS) (Eventually.of_forall hND)
    (Eventually.of_forall fun c v => hK c v) hlim hder hDK
  -- identifications
  have hS0 : ∀ v : V, S v = 0 ↔ X * v = v * X := fun v => by
    rw [← Subtype.coe_inj, coe_adOn, Submodule.coe_zero, sub_eq_zero]
  have hmapK : (LinearMap.ker S).map V.subtype = (lieCentralizer 𝔤 X).toSubmodule := by
    ext Z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact mem_lieCentralizer.mpr ⟨v.property, (hS0 v).mp hv⟩
    · intro hZ
      obtain ⟨hZl, hZX⟩ := mem_lieCentralizer.mp hZ
      exact ⟨⟨Z, hZl⟩, (hS0 _).mpr hZX, rfl⟩
  have hD0 : ∀ v : V, D v = 0 ↔ Y * v = v * Y := fun v => by
    rw [hDdef, LinearMap.neg_apply, neg_eq_zero, ← Subtype.coe_inj, coe_adOn,
      Submodule.coe_zero, sub_eq_zero]
  have hmapK2 : ((LinearMap.ker (D.restrict hDK)).map (LinearMap.ker S).subtype).map V.subtype =
      (lieCentralizer (lieCentralizer 𝔤 X) Y).toSubmodule := by
    ext Z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have hw0 : D (w : V) = 0 := congrArg Subtype.val (show D.restrict hDK w = 0 from hw)
      exact mem_lieCentralizer.mpr
        ⟨mem_lieCentralizer.mpr ⟨(w : V).property, (hS0 _).mp w.property⟩, (hD0 _).mp hw0⟩
    · intro hZ
      obtain ⟨hZc, hZY⟩ := mem_lieCentralizer.mp hZ
      obtain ⟨hZl, hZX⟩ := mem_lieCentralizer.mp hZc
      let v : V := ⟨Z, hZl⟩
      let w : LinearMap.ker S := ⟨v, (hS0 v).mpr hZX⟩
      refine ⟨(w : V), ⟨w, ?_, rfl⟩, rfl⟩
      change D.restrict hDK w = 0
      exact Subtype.ext ((hD0 v).mpr hZY)
  have hdim1 : Module.finrank F ↥(LinearMap.ker S) = Module.finrank F ↥(lieCentralizer 𝔤 X) :=
    ((Submodule.equivMapOfInjective _ V.injective_subtype _).trans
      (LinearEquiv.ofEq _ _ hmapK)).finrank_eq
  have hdim2 : Module.finrank F ↥(LinearMap.ker (D.restrict hDK)) =
      Module.finrank F ↥(lieCentralizer (lieCentralizer 𝔤 X) Y) :=
    (((Submodule.equivMapOfInjective _ (LinearMap.ker S).injective_subtype _).trans
      (Submodule.equivMapOfInjective _ V.injective_subtype _)).trans
      (LinearEquiv.ofEq _ _ hmapK2)).finrank_eq
  set e : ↥(LinearMap.ker S) ≃ₗ[F] ↥(lieCentralizer 𝔤 X).toSubmodule :=
    (Submodule.equivMapOfInjective _ V.injective_subtype _).trans (LinearEquiv.ofEq _ _ hmapK)
    with he_def
  have he_coe : ∀ w, ((e w : ↥(lieCentralizer 𝔤 X).toSubmodule) : A) = ((w : V) : A) :=
    fun w => rfl
  have hconjD : e.conj (D.restrict hDK) = -adOn (lieCentralizer 𝔤 X) hY := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    obtain ⟨u, rfl⟩ := e.surjective w
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, he_coe,
      LinearMap.neg_apply, Submodule.coe_neg, coe_adOn, he_coe]
    change ((D (u : V) : V) : A) = _
    rw [hDdef, LinearMap.neg_apply, Submodule.coe_neg, coe_adOn]
  have hwl : weylDiscLie (lieCentralizer 𝔤 X) Y = absF (D.restrict hDK).charpoly.trailingCoeff := by
    rw [weylDiscLie_eq_adOn _ hY, ← LinearEquiv.charpoly_conj e, hconjD,
      absF_trailingCoeff_charpoly_neg]
  filter_upwards [hmain] with c hc
  rw [weylDiscLie_eq_adOn 𝔤 (hcY c), weylDiscLie_eq_adOn 𝔤 hX, hwl, ← hdim1, ← hdim2]
  exact hc

/-- **`D^𝔤` is continuous along a commuting family with constant centralizer**: let `D : X → A` be
continuous with values in `𝔤`, `D x₀` semisimple, every `D x` commuting with `D x₀`, and
`𝔤_{D x} = 𝔤_{D x₀}` for `x` near `x₀`. Then `x ↦ D^𝔤(D x)` is continuous at `x₀`. With
`L = ker ad(D x₀)` and `C = im ad(D x₀)`, `𝔤 = L ⊕ C`, `C` is `ad(D x)`-stable and `ker ad(D x) = L`
near `x₀`, so `D^𝔤(D x) = |det(ad(D x)|_C)|_F` there (`trailingCoeff_charpoly_of_isCompl`), a
continuous function of `x`, nonzero at `x₀`. (Lie-algebra form of `continuousOn_weylDisc_torusNat`.) -/
theorem continuousAt_weylDiscLie_comp {X : Type*} [TopologicalSpace X] (𝔤 : LieSubalgebra F A)
    {D : X → A} (hD : Continuous D) (hD𝔤 : ∀ x, D x ∈ 𝔤) {x₀ : X} (hss : IsSS F (D x₀))
    (hcomm : ∀ x, Commute (D x) (D x₀))
    (hcent : ∀ᶠ x in 𝓝 x₀, ∀ W ∈ 𝔤, Commute W (D x) ↔ Commute W (D x₀)) :
    ContinuousAt (fun x => weylDiscLie 𝔤 (D x)) x₀ := by
  classical
  have := isTopologicalRing_of_moduleTopology F A
  set V := 𝔤.toSubmodule
  set N : X → Module.End F V := fun x => adOn 𝔤 (hD𝔤 x) with hNdef
  have hS : (N x₀).IsSemisimple := isSemisimple_adOn 𝔤 (hD𝔤 x₀) hss
  have hcommN : ∀ x, Commute (N x) (N x₀) := fun x => by
    refine LinearMap.ext fun v => Subtype.ext ?_
    have e : D x * D x₀ = D x₀ * D x := (hcomm x).eq
    change D x * (D x₀ * (v : A) - v * D x₀) - (D x₀ * v - v * D x₀) * D x =
      D x₀ * (D x * (v : A) - v * D x) - (D x * v - v * D x) * D x₀
    calc D x * (D x₀ * (v : A) - v * D x₀) - (D x₀ * v - v * D x₀) * D x =
          D x * D x₀ * v - D x * v * D x₀ - D x₀ * v * D x + v * (D x₀ * D x) := by noncomm_ring
      _ = D x₀ * D x * v - D x * v * D x₀ - D x₀ * v * D x + v * (D x * D x₀) := by rw [e]
      _ = D x₀ * (D x * (v : A) - v * D x) - (D x * v - v * D x) * D x₀ := by noncomm_ring
  set L := LinearMap.ker (N x₀)
  set C := LinearMap.range (N x₀)
  have hcompl : IsCompl L C := isCompl_ker_range_of_isSemisimple hS
  have hC : ∀ x, ∀ v ∈ C, N x v ∈ C := by
    rintro x _ ⟨w, rfl⟩
    exact ⟨N x w, (LinearMap.congr_fun (hcommN x).eq w).symm⟩
  have hzero : ∀ x (v : V), N x v = 0 ↔ Commute (v : A) (D x) := fun x v => by
    rw [← Subtype.coe_inj, coe_adOn, Submodule.coe_zero, sub_eq_zero]
    exact ⟨fun h => h.symm, fun h => h.eq.symm⟩
  have hker : ∀ᶠ x in 𝓝 x₀, LinearMap.ker (N x) = L := by
    filter_upwards [hcent] with x hx
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hzero, hzero]
    exact hx v v.property
  have hdet : Continuous fun x => LinearMap.det ((N x).restrict (hC x)) := by
    refine continuous_det_restrict_of_continuous V.subtype V.injective_subtype N (fun v => ?_) C hC
    change Continuous fun x => D x * (v : A) - v * D x
    exact (hD.mul continuous_const).sub (continuous_const.mul hD)
  have hkey : ∀ x, LinearMap.ker (N x) = L → LinearMap.det ((N x).restrict (hC x)) ≠ 0 ∧
      (LinearMap.charpoly (N x)).trailingCoeff =
        (-1) ^ Module.finrank F C * LinearMap.det ((N x).restrict (hC x)) :=
    fun x hx => trailingCoeff_charpoly_of_isCompl hcompl hx (hC x)
  refine continuousAt_of_eventually_eq_absF hdet.continuousAt (hkey x₀ rfl).1 ?_
  filter_upwards [hker] with x hx
  rw [weylDiscLie_eq_adOn 𝔤 (hD𝔤 x)]
  change absF _ = absF (LinearMap.charpoly (N x)).trailingCoeff
  rw [(hkey x hx).2, absF_neg_one_pow_mul]

end GSpinGGP
