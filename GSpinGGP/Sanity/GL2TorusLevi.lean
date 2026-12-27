/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.Sanity.AxiomRedTeam.InducedOrbit
import GSpinGGP.Sanity.Witnesses
import GSpinGGP.GGP.CentralAtom

/-!
# Shared lemmas for the torus Levi `gl2Levi` on `gl2Data`

Factoring out the algebraic and semisimplicity facts for the proper diagonal torus Levi
`gl2Flag = gl2Levi.toFlagLeviDatum` on `gl2Data`:

* `gl2Flag`, `gl2E_adV`, `gl2E_ne_zero`, `gl2E_ne_one`, `gl2_idempotent_eq_zero`;
* `gl2_flagLevi_eq_scalar_mul_torus`, `gl2_Mamb_comm`, `gl2_Mamb_commute_lie`,
  `gl2_weylDisc_levi_eq_one`;
* `gl2_isSS_Mamb`, `gl2_isSS_lie`;
* `gl2WeylV`, `gl2Weyl`, `gl2WeylV_conj_torus`, `gl2TorusM`, `gl2TorusConjM`,
  `gl2Weyl_conj_torusM`, `gl2TorusM_ne_conjM`.
-/

noncomputable section

open Module CliffordAlgebra GSpinGGP GSpinGGP.AxiomRedTeam

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP.Sanity

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-- Flag Levi datum of the torus Levi on `gl2Data`. -/
abbrev gl2Flag : (GGPData.gl2Data (F := F)).FlagLeviDatum :=
  (GGPData.gl2Levi (F := F)).toFlagLeviDatum

local notation "𝔾" => (GGPData.gl2Data (F := F))
local notation "𝐟" => (GGPData.gl2Basis (F := F))
local notation "𝕄" => (gl2Flag (F := F))

/-- Action of `adV gl2E` on the standard basis `𝐟 0, 𝐟 1, 𝐟 2`. -/
theorem gl2E_adV (j : Fin 3) :
    adV (𝔾).QV (GGPData.gl2E (F := F)) (𝐟 j) = ![𝐟 0, 0, -(𝐟 2)] j := by
  rw [GGPData.gl2E, adV_ι_mul_ι, GGPData.gl2_polar, GGPData.gl2_polar]
  fin_cases j <;> simp

theorem gl2E_ne_zero : (GGPData.gl2E (F := F)) ≠ 0 := fun h => by
  have := gl2E_adV (F := F) 0
  rw [h, map_zero, LinearMap.zero_apply] at this
  exact 𝐟.ne_zero 0 this.symm

theorem gl2E_ne_one : (GGPData.gl2E (F := F)) ≠ 1 := fun h => by
  have := gl2E_adV (F := F) 0
  rw [h, show (1 : CliffordAlgebra (𝔾).QV) = algebraMap F _ 1 from rfl,
    adV_algebraMap, LinearMap.zero_apply] at this
  exact 𝐟.ne_zero 0 this.symm

/-- Linear independence of `1 - gl2E` and `gl2E` in `C(V)`. -/
theorem gl2_idempotent_eq_zero {a b : F}
    (h : a • (1 - GGPData.gl2E (F := F)) + b • GGPData.gl2E = 0) : a = 0 ∧ b = 0 := by
  have he := GGPData.gl2E_mul_self (F := F)
  have h1 := congrArg (· * GGPData.gl2E (F := F)) h
  simp only [add_mul, smul_mul_assoc, sub_mul, one_mul, he, sub_self, smul_zero, zero_add,
    zero_mul] at h1
  have hb : b = 0 := (smul_eq_zero.1 h1).resolve_right gl2E_ne_zero
  rw [hb, zero_smul, add_zero] at h
  have ha : a = 0 := (smul_eq_zero.1 h).resolve_right (sub_ne_zero.2 gl2E_ne_one.symm)
  exact ⟨ha, hb⟩

/-- Every element of `flagLevi (𝔾).stdBasis (𝔾).stdWt` has the form `scalarGSpin s * gl2Torus e`. -/
theorem gl2_flagLevi_eq_scalar_mul_torus {m : GSpin (𝔾).QV}
    (hm : m ∈ flagLevi (Q := (𝔾).QV) (𝔾).stdBasis (𝔾).stdWt) :
    ∃ s e : Fˣ, m = scalarGSpin (𝔾).QV s * GGPData.gl2Torus e := by
  have h02 := GGPData.gl2Eig_zero_mul_two hm
  have he0 : GGPData.gl2Eig m 0 ≠ 0 := left_ne_zero_of_mul_eq_one h02
  let e : Fˣ := Units.mk0 (GGPData.gl2Eig m 0) he0
  have he2 : GGPData.gl2Eig m 2 = (e : F)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by simpa [e] using h02)
  have hspec : specP (𝔾).QV m = specP (𝔾).QV (GGPData.gl2Torus e) := by
    refine LinearEquiv.ext fun v => ?_
    refine LinearMap.congr_fun (𝐟.ext fun i => ?_) v
    change specP (𝔾).QV m (𝐟 i) = specP (𝔾).QV (GGPData.gl2Torus e) (𝐟 i)
    rw [GGPData.gl2_levi_apply hm i, GGPData.gl2_torus_apply e i]
    fin_cases i
    · rfl
    · simp [GGPData.gl2Eig_one hm]
    · simp [he2]
  have hker : m * (GGPData.gl2Torus e)⁻¹ ∈ (specP (𝔾).QV).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hspec, mul_inv_cancel]
  rw [ker_specP (𝔾).nondeg_QV] at hker
  obtain ⟨s, hs⟩ := hker
  exact ⟨s, e, by rw [hs, inv_mul_cancel_right]⟩

/-- `gl2Flag.Mamb` is abelian. -/
theorem gl2_Mamb_comm (m₁ m₂ : ↥(𝕄).Mamb) : m₁ * m₂ = m₂ * m₁ := by
  obtain ⟨g₁, hg₁, hm₁⟩ := m₁.2
  obtain ⟨g₂, hg₂, hm₂⟩ := m₂.2
  obtain ⟨s₁, e₁, hV₁⟩ := gl2_flagLevi_eq_scalar_mul_torus hg₁.2
  obtain ⟨s₂, e₂, hV₂⟩ := gl2_flagLevi_eq_scalar_mul_torus hg₂.2
  have hWcomm : (𝔾).fst g₁ * (𝔾).fst g₂ = (𝔾).fst g₂ * (𝔾).fst g₁ :=
    Subtype.ext (Units.ext (toyData_cliffW_comm (K := F) _ _).eq)
  have hVcomm : (𝔾).snd g₁ * (𝔾).snd g₂ = (𝔾).snd g₂ * (𝔾).snd g₁ := by
    rw [hV₁, hV₂]
    have hs₁ : ∀ y, scalarGSpin (𝔾).QV s₁ * y = y * scalarGSpin (𝔾).QV s₁ := fun y =>
      (Subgroup.mem_center_iff.mp (scalarGSpin_mem_center (𝔾).QV s₁) y).symm
    have hs₂ : ∀ y, scalarGSpin (𝔾).QV s₂ * y = y * scalarGSpin (𝔾).QV s₂ := fun y =>
      (Subgroup.mem_center_iff.mp (scalarGSpin_mem_center (𝔾).QV s₂) y).symm
    calc scalarGSpin (𝔾).QV s₁ * GGPData.gl2Torus e₁ * (scalarGSpin (𝔾).QV s₂ * GGPData.gl2Torus e₂)
        = scalarGSpin (𝔾).QV s₁ * scalarGSpin (𝔾).QV s₂ *
            (GGPData.gl2Torus e₁ * GGPData.gl2Torus e₂) := by
          rw [mul_assoc, ← mul_assoc (GGPData.gl2Torus e₁), ← hs₂, mul_assoc, mul_assoc]
      _ = scalarGSpin (𝔾).QV s₂ * scalarGSpin (𝔾).QV s₁ *
            (GGPData.gl2Torus e₂ * GGPData.gl2Torus e₁) := by
          rw [hs₁, (GGPData.gl2Torus_commute e₁ e₂).eq]
      _ = scalarGSpin (𝔾).QV s₂ * GGPData.gl2Torus e₂ *
            (scalarGSpin (𝔾).QV s₁ * GGPData.gl2Torus e₁) := by
          rw [mul_assoc, ← mul_assoc (scalarGSpin (𝔾).QV s₁), hs₁, mul_assoc, mul_assoc]
  have hgcomm : g₁ * g₂ = g₂ * g₁ := by
    rw [← (𝔾).pair_fst_snd g₁, ← (𝔾).pair_fst_snd g₂, ← map_mul, ← map_mul,
      Prod.mk_mul_mk, Prod.mk_mul_mk, hWcomm, hVcomm]
  refine Subtype.ext ?_
  change m₁.1 * m₂.1 = m₂.1 * m₁.1
  rw [← hm₁, ← hm₂]
  exact congrArg Subtype.val hgcomm

/-- Every element of `gl2Flag.Mamb` commutes with every element of `gl2Flag.lie`. -/
theorem gl2_Mamb_commute_lie (m : ↥(𝕄).Mamb) {X : (𝔾).ambient} (hX : X ∈ (𝕄).lie) :
    ((m : (𝔾).ambientˣ) : (𝔾).ambient) * X = X * ((m : (𝔾).ambientˣ) : (𝔾).ambient) := by
  obtain ⟨mG, hmM, hm_eq⟩ := m.2
  refine Prod.ext (toyData_cliffW_comm (K := F) _ _).eq ?_
  rw [← hm_eq]
  change (((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) * X.2 =
    X.2 * (((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)
  rw [commute_iff_adV (𝔾).nondeg_QV _ hX.2.1]
  exact (GGPData.gl2_diag_commute
    (fun i => ⟨_, InducedOrbitCheck.gl2_flagLeviLie_diag hX.2 i⟩)
    (fun i => ⟨_, GGPData.gl2_levi_apply hmM.2 i⟩)).symm

/-- For every `m ∈ gl2Flag.Mamb`, `weylDisc (𝕄).lie m = 1`. -/
theorem gl2_weylDisc_levi_eq_one (m : ↥(𝕄).Mamb) :
    weylDisc (𝕄).lie (m : (𝔾).ambientˣ) = 1 :=
  weylDisc_of_commute (d := 𝔾) (𝕄).lie (m : (𝔾).ambientˣ) fun _ hX => gl2_Mamb_commute_lie m hX

/-- Every element of `gl2Flag.Mamb` is semisimple in the ambient algebra. -/
theorem gl2_isSS_Mamb (m : ↥(𝕄).Mamb) : IsSS F ((m : (𝔾).ambientˣ) : (𝔾).ambient) := by
  obtain ⟨mG, hmM, hm_eq⟩ := m.2
  obtain ⟨s, e, hV⟩ := gl2_flagLevi_eq_scalar_mul_torus hmM.2
  obtain ⟨a, ha⟩ := toy_gspinW_mem_range (K := F) ((𝔾).fst mG)
  have hval : ((m : (𝔾).ambientˣ) : (𝔾).ambient) =
      (algebraMap F _ (a : F), algebraMap F _ (s : F) *
        ((GGPData.gl2Torus e : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)) := by
    rw [← hm_eq]
    refine Prod.ext ?_ ?_
    · change (((𝔾).fst mG : (CliffordAlgebra (𝔾).QW)ˣ) : CliffordAlgebra (𝔾).QW) = _
      rw [← ha]; rfl
    · change (((𝔾).snd mG : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) = _
      rw [hV]; rfl
  rw [hval]
  refine isSS_prod (isSS_algebraMap (a : F)) (isSS_mul_of_commute (Algebra.commutes (s : F) _)
    (isSS_algebraMap (s : F)) ?_)
  by_cases he : (e : F) = 1
  · rw [show e = 1 from Units.ext he, GGPData.gl2Torus_val]; simp [isSS_one]
  · simpa [GGPData.gl2_inr_val] using
      isSS_algHom (AlgHom.snd F (CliffordAlgebra (𝔾).QW) (CliffordAlgebra (𝔾).QV))
        (GGPData.gl2_isSS_torus he)

/-- Every element of `gl2Flag.lie` is semisimple in the ambient algebra. -/
theorem gl2_isSS_lie {X : (𝔾).ambient} (hX : X ∈ (𝕄).lie) : IsSS F X := by
  obtain ⟨rW, hrW⟩ := eq_algebraMap_of_adV_eq_zero (𝔾).nondeg hX.1.1
    (LinearMap.ext fun v => Subsingleton.elim _ _)
  set b := 𝐟.repr (adV (𝔾).QV X.2 (𝐟 0)) 0
  have hvals := InducedOrbitCheck.gl2_flagLeviLie_diag_vals hX.2
  have h2 : 𝐟.repr (adV (𝔾).QV X.2 (𝐟 2)) 2 = -b := by dsimp [b]; rw [hvals.2, neg_neg]
  have had : adV (𝔾).QV (X.2 - b • GGPData.gl2E) = 0 := 𝐟.ext fun j => by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      sub_eq_zero, InducedOrbitCheck.gl2_flagLeviLie_diag hX.2 j, gl2E_adV]
    fin_cases j
    · simp [b]
    · simp [hvals.1]
    · simp [h2]
  obtain ⟨rV, hrV⟩ := eq_algebraMap_of_adV_eq_zero (𝔾).nondeg_QV
    (sub_mem hX.2.1 ((gspin _).smul_mem _ (ι_mul_ι_mem_gspin _ _ _))) had
  have hE : IsSS F (GGPData.gl2E (F := F)) := by
    have hcop : IsCoprime (Polynomial.X : Polynomial F) (Polynomial.X - 1) := ⟨1, -1, by simp⟩
    refine isSS_of_aeval_eq_zero (p := Polynomial.X * (Polynomial.X - 1)) (Polynomial.separable_X.mul
      (by simpa using Polynomial.separable_X_sub_C (x := (1 : F))) hcop).squarefree ?_
    rw [map_mul, map_sub, Polynomial.aeval_X, map_one, mul_sub, GGPData.gl2E_mul_self]
    simp only [mul_one, sub_self]
  rw [show X = (X.1, X.2) from rfl, hrW, eq_add_of_sub_eq hrV]
  exact isSS_prod (isSS_algebraMap rW)
    (isSS_add_of_commute (Algebra.commutes rV _) (isSS_algebraMap rV) (isSS_smul b hE))

/-- Every element of `𝔪_m` is regular semisimple. -/
theorem gl2_isRegularSS_levi (m : ↥(𝕄).Mamb)
    (X : ↥(lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient))) :
    IsRegularSS (lieCentralizer (𝕄).lie ((m : (𝔾).ambientˣ) : (𝔾).ambient)) (X : (𝔾).ambient) :=
  ⟨gl2_isSS_lie (mem_lieCentralizer.1 X.2).1, isLieAbelian_iff_forall_commute.2 fun _ ha _ hb =>
    InducedOrbitCheck.gl2_levi_lie_comm (mem_lieCentralizer.1 (mem_lieCentralizer.1 ha).1).1
      (mem_lieCentralizer.1 (mem_lieCentralizer.1 hb).1).1⟩

/-- Equal conjugacy classes in the abelian Levi `gl2Flag.Mamb` have equal representatives. -/
theorem gl2_mk_inj {p q : ↥(𝕄).Mamb} (h : ConjClasses.mk p = ConjClasses.mk q) : p = q := by
  obtain ⟨k, hk⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h)
  rwa [gl2_Mamb_comm k _, mul_inv_cancel_right] at hk

/-- The Weyl element `w = ι(𝐟 0 + 𝐟 2) ι(𝐟 1) ∈ GSpin(V)` swapping `𝐟 0 ↔ -𝐟 2`. -/
def gl2WeylV : GSpin (𝔾).QV :=
  gspinPair (𝔾).QV (u := 𝐟 0 + 𝐟 2) (w := 𝐟 1)
    (by rw [GGPData.gl2_QV_eq]; simp) (by rw [GGPData.gl2_QV_eq]; simp)

/-- The Weyl element `inr gl2WeylV ∈ G(F)`. -/
def gl2Weyl : ↥(𝔾).G := (𝔾).inr gl2WeylV

private theorem gl2WeylV_specP_f0 : specP (𝔾).QV (gl2WeylV (F := F)) (𝐟 0) = -(𝐟 2) := by
  change (specP (𝔾).QV (gl2WeylV (F := F)) : (𝔾).V →ₗ[F] (𝔾).V) (𝐟 0) = _
  rw [gl2WeylV, specP_gspinPair, mul_apply_eq_comp, quadReflection_apply, quadReflection_apply,
    GGPData.gl2_QV_eq, GGPData.gl2_QV_eq, GGPData.gl2_polar, GGPData.gl2_polar]
  simp

private theorem gl2WeylV_specP_f2 : specP (𝔾).QV (gl2WeylV (F := F)) (𝐟 2) = -(𝐟 0) := by
  change (specP (𝔾).QV (gl2WeylV (F := F)) : (𝔾).V →ₗ[F] (𝔾).V) (𝐟 2) = _
  rw [gl2WeylV, specP_gspinPair, mul_apply_eq_comp, quadReflection_apply, quadReflection_apply,
    GGPData.gl2_QV_eq, GGPData.gl2_QV_eq, GGPData.gl2_polar, GGPData.gl2_polar]
  simp

/-- Conjugation by `gl2WeylV` sends `gl2Torus c` to `scalarGSpin c * gl2Torus c⁻¹`. -/
theorem gl2WeylV_conj_torus (c : Fˣ) :
    gl2WeylV * GGPData.gl2Torus c * gl2WeylV⁻¹ =
      scalarGSpin (𝔾).QV c * GGPData.gl2Torus c⁻¹ := by
  let wv : (CliffordAlgebra (𝔾).QV)ˣ := (gl2WeylV (F := F) : (CliffordAlgebra (𝔾).QV)ˣ)
  have hE : (wv : CliffordAlgebra (𝔾).QV) * GGPData.gl2E * ((wv⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) :
      CliffordAlgebra (𝔾).QV) = 1 - GGPData.gl2E := by
    have h0 : -(ι (𝔾).QV (𝐟 2)) = (wv : CliffordAlgebra (𝔾).QV) * ι (𝔾).QV (𝐟 0) *
        ((wv⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) := by
      have h := ι_specP (Q := (𝔾).QV) (gl2WeylV (F := F)) (𝐟 0)
      rwa [gl2WeylV_specP_f0, map_neg] at h
    have h2 : -(ι (𝔾).QV (𝐟 0)) = (wv : CliffordAlgebra (𝔾).QV) * ι (𝔾).QV (𝐟 2) *
        ((wv⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) := by
      have h := ι_specP (Q := (𝔾).QV) (gl2WeylV (F := F)) (𝐟 2)
      rwa [gl2WeylV_specP_f2, map_neg] at h
    calc (wv : CliffordAlgebra (𝔾).QV) * GGPData.gl2E * ((wv⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) :
          CliffordAlgebra (𝔾).QV)
        = ((wv : CliffordAlgebra (𝔾).QV) * ι (𝔾).QV (𝐟 0) *
            ((wv⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)) *
          ((wv : CliffordAlgebra (𝔾).QV) * ι (𝔾).QV (𝐟 2) *
            ((wv⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)) := by
          simp only [GGPData.gl2E, mul_assoc, Units.inv_mul_cancel_left]
      _ = (-ι (𝔾).QV (𝐟 2)) * (-ι (𝔾).QV (𝐟 0)) := by rw [← h0, ← h2]
      _ = 1 - GGPData.gl2E := by rw [neg_mul_neg, GGPData.gl2_swap]
  refine Subtype.ext (Units.ext ?_)
  change (wv : CliffordAlgebra (𝔾).QV) *
      ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) *
      ((wv⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) =
    algebraMap F _ (c : F) *
      ((GGPData.gl2Torus c⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV)
  rw [GGPData.gl2Torus_val, GGPData.gl2Torus_val]
  simp only [mul_add, add_mul, mul_one, Units.mul_inv, mul_smul_comm, smul_mul_assoc, hE,
    Algebra.algebraMap_eq_smul_one, one_mul, Units.val_inv_eq_inv_val]
  rw [smul_sub, smul_smul, sub_mul, inv_mul_cancel₀ c.ne_zero, one_mul]
  module

/-- The second torus element `w · inr(gl2Torus c) · w⁻¹ ∈ M(F)`. -/
def gl2TorusConjM (c : Fˣ) : ↥(𝕄).Mamb :=
  ⟨((𝔾).inr (scalarGSpin (𝔾).QV c * GGPData.gl2Torus c⁻¹) : (𝔾).ambientˣ), by
    have hW : (1 : GSpin (𝔾).QW) ∈ flagLevi (Q := (𝔾).QW) (𝕄).bW (𝕄).wtW := Subgroup.one_mem _
    have hV : scalarGSpin (𝔾).QV c * GGPData.gl2Torus c⁻¹ ∈
        flagLevi (Q := (𝔾).QV) (𝕄).bV (𝕄).wtV := by
      refine Subgroup.mul_mem _ ?_ (GGPData.gl2_torus_mem_M c⁻¹).2
      rw [mem_flagLevi_iff]
      intro j i hi
      simp [specP_scalarGSpin_eq_one,
        (show j ≠ i from fun h => by subst h; exact hi rfl)]
    exact ⟨(𝔾).inr (scalarGSpin (𝔾).QV c * GGPData.gl2Torus c⁻¹), ⟨hW, hV⟩, rfl⟩⟩

/-- The first torus element `inr(gl2Torus c) ∈ M(F)`. -/
def gl2TorusM (c : Fˣ) : ↥(𝕄).Mamb :=
  ⟨((𝔾).inr (GGPData.gl2Torus c) : (𝔾).ambientˣ), ⟨_, GGPData.gl2_torus_mem_M c, rfl⟩⟩

theorem gl2Weyl_conj_torusM (c : Fˣ) :
    ((gl2Weyl (F := F) : (𝔾).ambientˣ)) * (gl2TorusM c : (𝔾).ambientˣ) *
      ((gl2Weyl (F := F) : (𝔾).ambientˣ))⁻¹ = (gl2TorusConjM c : (𝔾).ambientˣ) := by
  have h : gl2Weyl * (𝔾).inr (GGPData.gl2Torus c) * gl2Weyl⁻¹ =
      (𝔾).inr (scalarGSpin (𝔾).QV c * GGPData.gl2Torus c⁻¹) := by
    simp only [gl2Weyl, ← map_inv, ← map_mul, gl2WeylV_conj_torus]
  exact congrArg Subtype.val h

/-- For `c ≠ 1`, `gl2TorusM c` and `gl2TorusConjM c` are distinct elements of `M(F)`. -/
theorem gl2TorusM_ne_conjM {c : Fˣ} (hc : (c : F) ≠ 1) :
    gl2TorusM c ≠ gl2TorusConjM c := by
  intro h
  have h2 : ((GGPData.gl2Torus c : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) =
      algebraMap F _ (c : F) *
        ((GGPData.gl2Torus c⁻¹ : (CliffordAlgebra (𝔾).QV)ˣ) : CliffordAlgebra (𝔾).QV) :=
    congrArg (fun m : ↥(𝕄).Mamb => ((m : (𝔾).ambientˣ) : (𝔾).ambient).2) h
  rw [GGPData.gl2Torus_val, GGPData.gl2Torus_val, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, smul_add, smul_smul, Units.val_inv_eq_inv_val, mul_sub, mul_inv_cancel₀ c.ne_zero] at h2
  simp only [mul_one] at h2
  have hsub : (1 - (c : F)) • (1 - GGPData.gl2E (F := F)) + ((c : F) - 1) • GGPData.gl2E = 0 := by
    have hdiff : ((1 : CliffordAlgebra (𝔾).QV) + ((c : F) - 1) • GGPData.gl2E) -
        ((c : F) • (1 : CliffordAlgebra (𝔾).QV) + (1 - (c : F)) • GGPData.gl2E) = 0 :=
      sub_eq_zero.2 h2
    rw [← hdiff]; module
  have h1 := (gl2_idempotent_eq_zero hsub).2
  exact hc (sub_eq_zero.1 h1)

end GSpinGGP.Sanity
