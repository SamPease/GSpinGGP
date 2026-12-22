/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.GGP.LeviExp
import GSpinGGP.GGP.Germs
import GSpinGGP.GGP.ParabolicLie
import GSpinGGP.GGP.GSpinSemisimple
import GSpinGGP.GGP.Cocharacter
import GSpinGGP.GGP.TorusCommute
import GSpinGGP.TraceFormula.GermExp
import GSpinGGP.TraceFormula.LuoTransfer

/-!
# The trace form on the Levi Lie algebra and its centralizers

For a flag Levi datum `L` with Levi subgroup `M(F) = L.Mamb` and Lie algebra `𝔩 = L.lie`, the trace
form `d.bilin` is nondegenerate on `𝔩_x = lieCentralizer L.lie x` for every semisimple `x ∈ M(F)`
(`GGPData.FlagLeviDatum.restrictForm_lieCentralizer_nondegenerate`).

Proof.  A lift `T ∈ GSpin(V)` of the cocharacter `λ(2) : bᵢ ↦ 2^{wtᵢ} bᵢ`
(`IsFlagSplitting.exists_cochar_lift`) is semisimple (`P(T)` is diagonal), and the Levi Lie algebra
is its centralizer: `flagLeviLie Q b wt = gspin(V)_T` (`flagLeviLie_eq_lieCentralizer`; `X` commutes
with `T` iff `adV X` commutes with `λ(2)`, whose eigenvalues `2^w` separate the weights, using that
an element of `gspin(V)` with `adV = 0` and trace `0` vanishes).  So `𝔩 = 𝔤_s` for the semisimple
`s = (T_W, T_V) ∈ G(F)`, on which `d.bilin` is nondegenerate
(`restrictForm_lieCentralizer_nondegenerate`), and `𝔩_x` is the centralizer in `𝔩` of the semisimple `x`, which normalizes `𝔩`
(`restrictForm_lieCentralizer_nondegenerate_of_units`: `𝔩 = 𝔩_x ⊕ im(1 − Ad x)` and
`b(Z, W − x W x⁻¹) = 0` for `Z ∈ 𝔩_x`).
-/

noncomputable section

open Module CliffordAlgebra Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

/-! ## Centralizers of a semisimple unit normalizing a subalgebra -/

/-- **An `Ad u`-invariant form stays nondegenerate on the centralizer of a semisimple unit `u`**
normalizing `𝔥`: `𝔥 = ker(1 − Ad u) ⊕ im(1 − Ad u)` (`1 − Ad u` is semisimple on `𝔥`), and
`b(Z, W − u W u⁻¹) = b(Z, W) − b(u Z u⁻¹, u W u⁻¹) = 0` for `Z ∈ 𝔥_u`.  (For `𝔥 = 𝔤` this is the
argument of `restrictForm_lieCentralizer_nondegenerate`.) -/
theorem restrictForm_lieCentralizer_nondegenerate_of_units {A : Type*} [Ring A] [Algebra F A]
    [FiniteDimensional F A] {𝔥 : LieSubalgebra F A} {b : LinearMap.BilinForm F A}
    (hnd : (restrictForm 𝔥 b).Nondegenerate) (u : Aˣ) (hu : IsSS F (u : A))
    (h𝔥 : ∀ X ∈ 𝔥, (u : A) * X * ((u⁻¹ : Aˣ) : A) ∈ 𝔥)
    (hb : ∀ X Y : A, b ((u : A) * X * ((u⁻¹ : Aˣ) : A)) ((u : A) * Y * ((u⁻¹ : Aˣ) : A)) = b X Y) :
    (restrictForm (lieCentralizer 𝔥 (u : A)) b).Nondegenerate := by
  set a : A := (u : A)
  set ai : A := ((u⁻¹ : Aˣ) : A)
  have hai : a * ai = 1 := u.mul_inv
  have hia : ai * a = 1 := u.inv_mul
  set C : Module.End F A := LinearMap.mulLeft F a * LinearMap.mulRight F ai
  have hC : ∀ X, C X = a * X * ai := fun X => by simp [C, mul_assoc]
  have hCss : C.IsSemisimple := isSemisimple_conj_of_mulLeft hu
  have hp' : ∀ X ∈ 𝔥.toSubmodule, C X ∈ 𝔥.toSubmodule := fun X hX => by
    rw [hC]; exact h𝔥 X hX
  have hp : 𝔥.toSubmodule ∈ Module.End.invtSubmodule C := (Module.End.mem_invtSubmodule _).mpr hp'
  set N : Module.End F 𝔥.toSubmodule := 1 - C.restrict hp'
  have hN : ∀ X : 𝔥.toSubmodule, ((N X : 𝔥.toSubmodule) : A) = (X : A) - a * X * ai := fun X => by
    simp [N, LinearMap.restrict_apply, hC]
  have hss : N.IsSemisimple :=
    Module.End.IsSemisimple.sub_of_commute (Commute.one_left _) Module.End.isSemisimple_id
      (hCss.restrict hp)
  have hcompl := isCompl_ker_range_of_isSemisimple hss
  -- every `W ∈ 𝔥` is `l + (c − u c u⁻¹)` with `l ∈ 𝔥_u`
  have hdec : ∀ Y ∈ 𝔥, ∃ l ∈ lieCentralizer 𝔥 a, ∃ c ∈ 𝔥, Y = l + (c - a * c * ai) := by
    intro Y hY
    obtain ⟨l, hl, c, hc, hlc⟩ := Submodule.mem_sup.mp
      (hcompl.sup_eq_top ▸ Submodule.mem_top (x := (⟨Y, hY⟩ : 𝔥.toSubmodule)))
    obtain ⟨w, rfl⟩ := hc
    have hl0 := congrArg Subtype.val (LinearMap.mem_ker.mp hl)
    rw [hN, ZeroMemClass.coe_zero, sub_eq_zero] at hl0
    refine ⟨l, mem_lieCentralizer.mpr ⟨l.2, ?_⟩, w, w.2, ?_⟩
    · calc a * l = a * l * ai * a := by rw [mul_assoc _ ai, hia, mul_one]
        _ = l * a := by rw [← hl0]
    · have := congrArg Subtype.val hlc
      rw [← hN]
      simpa using this.symm
  have hfix : ∀ {Z : A}, Z ∈ lieCentralizer 𝔥 a → a * Z * ai = Z := fun {Z} hZ => by
    rw [(mem_lieCentralizer.mp hZ).2, mul_assoc, hai, mul_one]
  refine ⟨fun Z hZ => ?_, fun Z hZ => ?_⟩
  · obtain ⟨hZ𝔥, -⟩ := mem_lieCentralizer.mp Z.2
    have h0 : (⟨Z, hZ𝔥⟩ : ↥𝔥) = 0 := hnd.1 _ fun W => by
      obtain ⟨l, hl, c, -, hW⟩ := hdec W W.2
      have h1 : b (Z : A) l = 0 := hZ ⟨l, hl⟩
      have h2 : b (Z : A) (c - a * c * ai) = 0 := by
        rw [map_sub, ← hb (Z : A) c, hfix Z.2, sub_self]
      change b (Z : A) (W : A) = 0
      rw [hW, map_add, h1, h2, add_zero]
    exact Subtype.ext (show (Z : A) = 0 from congrArg Subtype.val h0)
  · obtain ⟨hZ𝔥, -⟩ := mem_lieCentralizer.mp Z.2
    have h0 : (⟨Z, hZ𝔥⟩ : ↥𝔥) = 0 := hnd.2 _ fun W => by
      obtain ⟨l, hl, c, -, hW⟩ := hdec W W.2
      have h1 : b (l : A) (Z : A) = 0 := hZ ⟨l, hl⟩
      have h2 : b (c - a * c * ai) (Z : A) = 0 := by
        rw [map_sub, LinearMap.sub_apply, ← hb c (Z : A), hfix Z.2, sub_self]
      change b (W : A) (Z : A) = 0
      rw [hW, map_add, LinearMap.add_apply, h1, h2, add_zero]
    exact Subtype.ext (show (Z : A) = 0 from congrArg Subtype.val h0)

/-! ## The Levi Lie algebra as a centralizer -/

section Flag

variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V}
  {ι : Type*} [Fintype ι] {b : Basis ι F V} {wt : ι → ℤ}

/-- `w ↦ 2^w` is injective (characteristic `0`). -/
theorem two_zpow_injective {F : Type*} [Field F] [CharZero F] :
    Function.Injective fun w : ℤ => (2 : F) ^ w := by
  intro m n hmn
  have h : (((2 : ℚ) ^ m : ℚ) : F) = (((2 : ℚ) ^ n : ℚ) : F) := by
    simpa only [Rat.cast_zpow, Rat.cast_ofNat] using hmn
  exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) (Rat.cast_injective h)

omit [FiniteDimensional F V] in
/-- The cocharacter `λ(2)` is semisimple: it is killed by the squarefree `∏_w (X − 2^w)`. -/
theorem isSemisimple_cochar_two : Module.End.IsSemisimple (cochar b wt (2 : F)) := by
  classical
  set s : Finset ℤ := Finset.univ.image wt
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := ∏ w ∈ s, (X - C ((2 : F) ^ w))) ?_ ?_
  · exact (separable_prod_X_sub_C_iff'.mpr fun x _ y _ h => two_zpow_injective h).squarefree
  · refine b.ext fun i => ?_
    have hev : Module.End.HasEigenvector (cochar b wt (2 : F)) ((2 : F) ^ wt i) (b i) :=
      ⟨Module.End.mem_eigenspace_iff.mpr (cochar_basis _ i), b.ne_zero i⟩
    rw [Module.End.aeval_apply_of_hasEigenvector hev, LinearMap.zero_apply, eval_prod,
      Finset.prod_eq_zero (Finset.mem_image_of_mem wt (Finset.mem_univ i)) (by simp), zero_smul]

omit [FiniteDimensional F V] [Fintype ι] in
/-- `adV X` commutes with `λ(τ)` for `X` in the Levi Lie algebra. -/
theorem adV_comp_cochar_of_mem_flagLeviLie {X : CliffordAlgebra Q} (hX : X ∈ flagLeviLie Q b wt)
    (τ : F) : adV Q X ∘ₗ cochar b wt τ = cochar b wt τ ∘ₗ adV Q X :=
  (cochar_comp_of_isHomog (fun j => isHomog_iff_mem_wtSpan.mpr
    (adV_mem_wtSpan_of_mem_flagLeviLie hX (basis_mem_wtSpan j))) τ).symm

omit [Fintype ι] in
/-- **The Levi Lie algebra is the centralizer of a lift of `λ(2)`**: if `P(T) = λ(2)`, then
`flagLeviLie Q b wt = gspin(V)_T`.  For `X ∈ gspin(V)`, `adV(T X T⁻¹) = λ(2) adV(X) λ(2)⁻¹`; if
`adV X` commutes with `λ(2)`, then `T X T⁻¹ − X ∈ gspin(V)` has `adV = 0` and trace `0`, so it
vanishes (`eq_zero_of_adV_eq_zero_of_cliffTrace`); conversely, if `X` commutes with `T`, `adV X`
commutes with `λ(2)` and preserves its eigenspaces, the weight spaces (`isHomog_of_comp_cochar`). -/
theorem flagLeviLie_eq_lieCentralizer (hQ : IsNondeg Q) {T : GSpin Q}
    (hT : ∀ i, specP Q T (b i) = (2 : F) ^ wt i • b i) :
    flagLeviLie Q b wt =
      lieCentralizer (gspin Q) ((T : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  set t : CliffordAlgebra Q := ((T : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  set ti : CliffordAlgebra Q := (((T : (CliffordAlgebra Q)ˣ)⁻¹ : (CliffordAlgebra Q)ˣ) :
    CliffordAlgebra Q)
  have hti : t * ti = 1 := Units.mul_inv _
  have hit : ti * t = 1 := Units.inv_mul _
  have hTc : (specP Q T : V →ₗ[F] V) = cochar b wt 2 :=
    b.ext fun i => by rw [cochar_basis]; exact hT i
  -- `adV (T X T⁻¹) = λ(2) ∘ adV X ∘ λ(2)⁻¹`
  have hconj : ∀ {X : CliffordAlgebra Q}, X ∈ gspin Q →
      adV Q (t * X * ti) ∘ₗ cochar b wt 2 = cochar b wt 2 ∘ₗ adV Q X := fun {X} hX => by
    refine LinearMap.ext fun v => ?_
    have h := specP_inv_apply_apply T⁻¹ v
    rw [inv_inv] at h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, adV_conj T hX, ← hTc, LinearEquiv.coe_coe, h]
  ext X
  rw [mem_lieCentralizer]
  constructor
  · intro hX
    refine ⟨hX.1, ?_⟩
    have hD : t * X * ti - X = 0 := by
      have hmem : t * X * ti - X ∈ gspin Q := sub_mem (conj_mem_gspin Q T hX.1) hX.1
      refine eq_zero_of_adV_eq_zero_of_cliffTrace hQ hmem ?_ ?_
      · -- `adV (T X T⁻¹) = adV X`, as `λ(2)` is invertible
        have h1 := hconj hX.1
        rw [← adV_comp_cochar_of_mem_flagLeviLie hX 2] at h1
        have hsurj : Function.Surjective (cochar b wt (2 : F)) := by
          rw [← hTc]; exact (specP Q T).surjective
        rw [map_sub, sub_eq_zero]
        exact LinearMap.ext fun v => by
          obtain ⟨w, rfl⟩ := hsurj v
          exact congr($h1 w)
      · have e : LinearMap.mulLeft F (t * X * ti - X) =
            LinearMap.mulLeft F (t * X * ti) - LinearMap.mulLeft F X := by
          ext z; simp [sub_mul, mul_assoc]
        rw [cliffTrace, e, map_sub, sub_eq_zero]
        calc LinearMap.trace F _ (LinearMap.mulLeft F (t * X * ti))
            = LinearMap.trace F _ (LinearMap.mulLeft F t *
                (LinearMap.mulLeft F X * LinearMap.mulLeft F ti)) := by
              congr 1; ext z; simp [mul_assoc]
          _ = LinearMap.trace F _ ((LinearMap.mulLeft F X * LinearMap.mulLeft F ti) *
                LinearMap.mulLeft F t) := LinearMap.trace_mul_comm _ _ _
          _ = LinearMap.trace F _ (LinearMap.mulLeft F X) := by
              congr 1; ext z
              simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply]
              rw [← mul_assoc ti, hit, one_mul]
    rw [sub_eq_zero] at hD
    calc t * X = t * X * ti * t := by rw [mul_assoc _ ti, hit, mul_one]
      _ = X * t := by rw [hD]
  · rintro ⟨hX, hXt⟩
    have hfix : t * X * ti = X := by rw [hXt, mul_assoc, hti, mul_one]
    have hcomm := hconj hX
    rw [hfix] at hcomm
    exact ⟨hX, fun w => wtProj_comp_of_isHomog
      (fun j => isHomog_of_comp_cochar two_zpow_injective hcomm j) w⟩

/-- A lift of `λ(2)` is semisimple in `C(V)` (`P(T)` is semisimple;
`isSS_of_isSemisimple_specP_baseChange`). -/
theorem isSS_of_specP_eq_cochar_two (hQ : IsNondeg Q) {T : GSpin Q}
    (hT : ∀ i, specP Q T (b i) = (2 : F) ^ wt i • b i) :
    IsSS F ((T : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  have hTc : (specP Q T : V →ₗ[F] V) = cochar b wt 2 :=
    b.ext fun i => by rw [cochar_basis]; exact hT i
  refine isSS_of_isSemisimple_specP_baseChange hQ T ?_
  rw [hTc]
  exact isSemisimple_baseChange isSemisimple_cochar_two

end Flag

/-! ## The Levi Lie algebra of a flag Levi datum -/

namespace GGPData.FlagLeviDatum

variable {d : GGPData F} (L : d.FlagLeviDatum)

/-- **`𝔩 = 𝔤_s` for a semisimple `s ∈ G(F)`** (a lift of `λ(2)` on both factors). -/
theorem exists_lie_eq_lieCentralizer :
    ∃ s : ↥d.G, IsSS F ((s : d.ambientˣ) : d.ambient) ∧
      L.lie = lieCentralizer d.lie ((s : d.ambientˣ) : d.ambient) := by
  obtain ⟨TW, hTW⟩ := L.hsW.exists_cochar_lift d.nondeg (two_ne_zero : (2 : F) ≠ 0)
  obtain ⟨TV, hTV⟩ := L.hsV.exists_cochar_lift d.nondeg_QV (two_ne_zero : (2 : F) ≠ 0)
  refine ⟨d.pair (TW, TV), isSS_prod (isSS_of_specP_eq_cochar_two d.nondeg hTW)
    (isSS_of_specP_eq_cochar_two d.nondeg_QV hTV), ?_⟩
  ext X
  rw [mem_lieCentralizer_prod (fun _ => Iff.rfl)]
  change X.1 ∈ flagLeviLie d.QW L.bW L.wtW ∧ X.2 ∈ flagLeviLie d.QV L.bV L.wtV ↔ _
  rw [flagLeviLie_eq_lieCentralizer d.nondeg hTW, flagLeviLie_eq_lieCentralizer d.nondeg_QV hTV]
  rfl

/-- **The trace form is nondegenerate on `𝔩`.** -/
theorem restrictForm_lie_nondegenerate : (restrictForm L.lie d.bilin).Nondegenerate := by
  obtain ⟨s, hs, he⟩ := L.exists_lie_eq_lieCentralizer
  rw [he]
  exact GSpinGGP.restrictForm_lieCentralizer_nondegenerate d s hs

/-- **The trace form is nondegenerate on `𝔩_x` for semisimple `x ∈ M(F)`**: `𝔩 = 𝔤_s`
(`exists_lie_eq_lieCentralizer`) carries a nondegenerate form, `x` normalizes `𝔩`
(`conj_mem_lie`), and `restrictForm_lieCentralizer_nondegenerate_of_units` applies. -/
theorem restrictForm_lieCentralizer_nondegenerate (x : ↥L.Mamb)
    (hx : IsSS F ((x : d.ambientˣ) : d.ambient)) :
    (restrictForm (lieCentralizer L.lie ((x : d.ambientˣ) : d.ambient)) d.bilin).Nondegenerate := by
  obtain ⟨g, -, hg⟩ := x.2
  refine restrictForm_lieCentralizer_nondegenerate_of_units L.restrictForm_lie_nondegenerate
    (x : d.ambientˣ) hx (fun X hX => L.conj_mem_lie x.2 hX) fun X Y => ?_
  have := d.bilin_conj g X Y
  rw [← hg]
  simpa using this

end GGPData.FlagLeviDatum

end GSpinGGP
