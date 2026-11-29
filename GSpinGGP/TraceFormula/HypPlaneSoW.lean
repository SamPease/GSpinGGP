/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.Lie

/-!
# `so(W)` when `W` is a hyperbolic plane: quasi-characters and their germ at `0`

Let `W` be a hyperbolic plane with hyperbolic pair `f, f'`.  Every `Y ∈ so(W)(F)` is
`diag(α, −α)` in the basis `f, f'` (`asW_hypPair_of_mem_soW`) and every `g ∈ SO(W)(F)` is
`diag(t, t⁻¹)` (`asW_hypPair_of_mem_SOW`).  Hence `so(W)` is commutative, its only nilpotent element
is `0`, all its elements are regular semisimple, and `SO(W)(F)` centralizes it.  Consequences:

* `isLieQuasiCharacter_soW_of_isLocallyConstant`: every locally constant `θ` on `so(W)(F)` is a
  quasi-character (at each `X` the local expansion is `θ(X) ĵ(0, ·)` with `ĵ(0, ·) = 1`);
* `cThetaW_zero_of_isLocallyConstant`: W1's `c_θ(0) = θ(0)` for such `θ`.

These are the facts about `θ = 1_{ω_W}` used in the descent to the Lie algebra when `W` is a
hyperbolic plane (Thesis §12.4, Waldspurger 2010 §7.9).
-/

open MeasureTheory Topology Filter QuadraticMap

noncomputable section

namespace GSpinGGP

namespace LuoDatum

variable {F : Type} [NontriviallyNormedField F] [PAdicField F] {L : LuoDatum F}

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Structure

variable (hW : IsHypPlane L.QW) {f f' : L.W} (hf : L.QW f = 0) (hf' : L.QW f' = 0)
  (hp : polar L.QW f f' = 1)
include hW hf hf' hp

/-- Two elements of `so(W)` commute. -/
theorem soW_commute {Y Z : L.EndW} (hY : Y ∈ L.soW) (hZ : Z ∈ L.soW) : Y * Z = Z * Y := by
  have hdim : Module.finrank F L.W = 2 := hW.1
  obtain ⟨hYf, hYf'⟩ := asW_hypPair_of_mem_soW hW hY hf hf' hp
  obtain ⟨hZf, hZf'⟩ := asW_hypPair_of_mem_soW hW hZ hf hf' hp
  set α := polar L.QW (L.asW Y f) f'
  set β := polar L.QW (L.asW Z f) f'
  refine ext_hypPair hdim hf hf' hp (φ := L.asW (Y * Z)) (φ' := L.asW (Z * Y)) ?_ ?_
  · change L.asW Y (L.asW Z f) = L.asW Z (L.asW Y f)
    rw [hZf, map_smul, hYf, map_smul, hZf, smul_comm]
  · change L.asW Y (L.asW Z f') = L.asW Z (L.asW Y f')
    rw [hZf', map_smul, hYf', map_smul, hZf', smul_comm]

/-- `Y² = α² · 1` for `Y ∈ so(W)`, with `α = polar(Y f, f')`. -/
theorem mul_self_of_mem_soW {Y : L.EndW} (hY : Y ∈ L.soW) :
    Y * Y = (polar L.QW (L.asW Y f) f' ^ 2) • (1 : L.EndW) := by
  have hdim : Module.finrank F L.W = 2 := hW.1
  obtain ⟨hYf, hYf'⟩ := asW_hypPair_of_mem_soW hW hY hf hf' hp
  set α := polar L.QW (L.asW Y f) f'
  refine ext_hypPair hdim hf hf' hp (φ := L.asW (Y * Y))
    (φ' := L.asW ((α ^ 2) • (1 : L.EndW))) ?_ ?_
  · change L.asW Y (L.asW Y f) = (α ^ 2) • f
    rw [hYf, map_smul, hYf, smul_smul, _root_.sq]
  · change L.asW Y (L.asW Y f') = (α ^ 2) • f'
    rw [hYf', map_smul, hYf', smul_smul, _root_.sq, neg_mul_neg]

/-- `Y^n f = α^n f` for `Y ∈ so(W)`. -/
theorem pow_apply_of_mem_soW {Y : L.EndW} (hY : Y ∈ L.soW) (n : ℕ) :
    L.asW (Y ^ n) f = polar L.QW (L.asW Y f) f' ^ n • f := by
  obtain ⟨hYf, -⟩ := asW_hypPair_of_mem_soW hW hY hf hf' hp
  set α := polar L.QW (L.asW Y f) f'
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ]
    change L.asW (Y ^ n) (L.asW Y f) = _
    rw [hYf, map_smul, ih, smul_smul, pow_succ, mul_comm]

/-- `Y ∈ so(W)` with `polar(Y f, f') = 0` is `0`. -/
theorem eq_zero_of_mem_soW_of_polar {Y : L.EndW} (hY : Y ∈ L.soW)
    (h0 : polar L.QW (L.asW Y f) f' = 0) : Y = 0 := by
  have hdim : Module.finrank F L.W = 2 := hW.1
  obtain ⟨hYf, hYf'⟩ := asW_hypPair_of_mem_soW hW hY hf hf' hp
  have : L.asW Y = L.asW 0 := ext_hypPair hdim hf hf' hp (by rw [hYf, h0, zero_smul]; rfl)
    (by rw [hYf', h0, neg_zero, zero_smul]; rfl)
  exact this

/-- **The only nilpotent element of `so(W)` is `0`.** -/
theorem eq_zero_of_mem_soW_of_isNilpotent {Y : L.EndW} (hY : Y ∈ L.soW) (hn : IsNilpotent Y) :
    Y = 0 := by
  obtain ⟨n, hn⟩ := hn
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [polar_zero_left] at hp
    exact zero_ne_one hp
  refine eq_zero_of_mem_soW_of_polar hW hf hf' hp hY ?_
  have h := pow_apply_of_mem_soW hW hf hf' hp hY n
  rw [hn] at h
  have h' : polar L.QW (L.asW Y f) f' ^ n • f = 0 := h.symm
  exact (pow_eq_zero_iff'.mp ((smul_eq_zero.mp h').resolve_right hf0)).1

omit hW in
/-- `Q(a f + c f') = a c`. -/
theorem QW_smul_add_smul (a c : F) : L.QW (a • f + c • f') = a * c := by
  rw [QuadraticMap.map_add L.QW, QuadraticMap.map_smul, QuadraticMap.map_smul, hf, hf',
    polar_smul_left, polar_smul_right, hp]
  simp

/-- **`SO(W)` is diagonal in a hyperbolic pair**: `g f = x f` and `g f' = w f'` for
`g ∈ SO(W)(F)`, with `x = polar(g f, f')`, `w = polar(g f', f)`.  (`g f`, `g f'` are isotropic, so
each lies on one of the two isotropic lines; `det g = 1` excludes the swap.) -/
theorem asW_hypPair_of_mem_SOW {g : L.EndWˣ} (hg : g ∈ L.SOW) :
    L.asW (g : L.EndW) f = polar L.QW (L.asW (g : L.EndW) f) f' • f ∧
      L.asW (g : L.EndW) f' = polar L.QW (L.asW (g : L.EndW) f') f • f' := by
  have hdim : Module.finrank F L.W = 2 := hW.1
  have h2 : (2 : F) ≠ 0 := Invertible.ne_zero 2
  have hiso : ∀ v, L.QW (L.asW (g : L.EndW) v) = L.QW v := hg.1
  have hdet : LinearMap.det (L.asW (g : L.EndW)) = 1 := hg.2
  set x := polar L.QW (L.asW (g : L.EndW) f) f'
  set y := polar L.QW (L.asW (g : L.EndW) f) f
  set z := polar L.QW (L.asW (g : L.EndW) f') f'
  set w := polar L.QW (L.asW (g : L.EndW) f') f
  have hgf : L.asW (g : L.EndW) f = x • f + y • f' := eq_polar_smul_add_of_hypPair hdim hf hf' hp _
  have hgf' : L.asW (g : L.EndW) f' = z • f + w • f' :=
    eq_polar_smul_add_of_hypPair hdim hf hf' hp _
  have hxy : x * y = 0 := by
    rw [← QW_smul_add_smul hf hf' hp, ← hgf, hiso, hf]
  have hzw : z * w = 0 := by
    rw [← QW_smul_add_smul hf hf' hp, ← hgf', hiso, hf']
  have hff : polar L.QW f f = 0 := by rw [polar_self, hf, smul_zero]
  have hff' : polar L.QW f' f' = 0 := by rw [polar_self, hf', smul_zero]
  have hp' : polar L.QW f' f = 1 := by rw [polar_comm]; exact hp
  have hpol : x * w + y * z = 1 := by
    have h : polar L.QW (L.asW (g : L.EndW) f) (L.asW (g : L.EndW) f') = polar L.QW f f' := by
      simp only [polar, ← map_add, hiso]
    rw [hgf, hgf', hp] at h
    rw [← h]
    simp only [polar_add_left, polar_add_right, polar_smul_left, polar_smul_right, hff, hff', hp,
      hp', smul_eq_mul]
    ring
  have hli := linearIndependent_hyperbolicPair hf hf' hp
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hb0 : b 0 = f := by simp [b]
  have hb1 : b 1 = f' := by simp [b]
  have hdet' : x * w - z * y = 1 := by
    rw [← hdet, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, hb0, hb1, hgf, hgf']
    rw [← hb0, ← hb1]
    simp
  have hyz : y * z = 0 := by
    have : (2 : F) * (y * z) = 0 := by linear_combination hpol - hdet'
    exact (mul_eq_zero.1 this).resolve_left h2
  have hxw : x * w = 1 := by linear_combination hpol - hyz
  have hx : x ≠ 0 := fun h => by rw [h, zero_mul] at hxw; exact zero_ne_one hxw
  have hw : w ≠ 0 := fun h => by rw [h, mul_zero] at hxw; exact zero_ne_one hxw
  have hy : y = 0 := (mul_eq_zero.1 hxy).resolve_left hx
  have hz : z = 0 := (mul_eq_zero.1 hzw).resolve_right hw
  refine ⟨?_, ?_⟩
  · rw [hgf, hy, zero_smul, add_zero]
  · rw [hgf', hz, zero_smul, zero_add]

/-- **`SO(W)(F)` centralizes `so(W)`.** -/
theorem SOW_commute_soW {g : L.EndWˣ} (hg : g ∈ L.SOW) {Y : L.EndW} (hY : Y ∈ L.soW) :
    (g : L.EndW) * Y = Y * g := by
  have hdim : Module.finrank F L.W = 2 := hW.1
  obtain ⟨hYf, hYf'⟩ := asW_hypPair_of_mem_soW hW hY hf hf' hp
  obtain ⟨hgf, hgf'⟩ := asW_hypPair_of_mem_SOW hW hf hf' hp hg
  set α := polar L.QW (L.asW Y f) f'
  set x := polar L.QW (L.asW (g : L.EndW) f) f'
  set w := polar L.QW (L.asW (g : L.EndW) f') f
  refine ext_hypPair hdim hf hf' hp (φ := L.asW ((g : L.EndW) * Y))
    (φ' := L.asW (Y * (g : L.EndW))) ?_ ?_
  · change L.asW (g : L.EndW) (L.asW Y f) = L.asW Y (L.asW (g : L.EndW) f)
    rw [hYf, map_smul, hgf, map_smul, hYf, smul_comm]
  · change L.asW (g : L.EndW) (L.asW Y f') = L.asW Y (L.asW (g : L.EndW) f')
    rw [hYf', map_smul, hgf', map_smul, hYf', smul_comm]

end Structure

section HypPlane

variable (hW : IsHypPlane L.QW)
include hW

open Polynomial in
/-- Every element of `so(W)` is semisimple: `Y² = α²` with `α ≠ −α` unless `Y = 0`. -/
theorem isSS_of_mem_soW {Y : L.EndW} (hY : Y ∈ L.soW) : IsSS F Y := by
  obtain ⟨f, f', hf, hf', hp⟩ := exists_hypPair_W hW
  by_cases h0 : polar L.QW (L.asW Y f) f' = 0
  · rw [eq_zero_of_mem_soW_of_polar hW hf hf' hp hY h0]; exact isSS_zero F
  · refine isSS_of_aeval_eq_zero (p := X ^ 2 - C (polar L.QW (L.asW Y f) f' ^ 2))
      (separable_X_pow_sub_C _ (by norm_num) (pow_ne_zero 2 h0)).squarefree ?_
    rw [map_sub, map_pow, aeval_X, aeval_C, _root_.sq, mul_self_of_mem_soW hW hf hf' hp hY,
      Algebra.algebraMap_eq_smul_one, sub_self]

/-- `so(W)` is commutative, so `𝔤_X = 𝔤` for every subalgebra `𝔤 ⊆ so(W)` containing `X`. -/
theorem lieCentralizer_eq_of_le_soW {𝔤 : LieSubalgebra F L.EndW} (h𝔤 : 𝔤 ≤ L.soW) {X : L.EndW}
    (hX : X ∈ 𝔤) : lieCentralizer 𝔤 X = 𝔤 := by
  obtain ⟨f, f', hf, hf', hp⟩ := exists_hypPair_W hW
  ext Z
  rw [mem_lieCentralizer]
  exact ⟨fun h => h.1, fun h => ⟨h, soW_commute hW hf hf' hp (h𝔤 hX) (h𝔤 h)⟩⟩

/-- Every subalgebra of `so(W)` is abelian. -/
theorem isLieAbelian_of_le_soW {𝔤 : LieSubalgebra F L.EndW} (h𝔤 : 𝔤 ≤ L.soW) :
    IsLieAbelian ↥𝔤 := by
  obtain ⟨f, f', hf, hf', hp⟩ := exists_hypPair_W hW
  exact ⟨fun X Y => by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, soW_commute hW hf hf' hp (h𝔤 X.2) (h𝔤 Y.2),
      sub_self]
    rfl⟩

/-- **Every element of a subalgebra `𝔤 ⊆ so(W)` is regular semisimple in `𝔤`.** -/
theorem isRegularSS_of_le_soW {𝔤 : LieSubalgebra F L.EndW} (h𝔤 : 𝔤 ≤ L.soW) {Y : L.EndW}
    (hY : Y ∈ 𝔤) : IsRegularSS 𝔤 Y :=
  ⟨isSS_of_mem_soW hW (h𝔤 hY), by
    rw [lieCentralizer_eq_of_le_soW hW h𝔤 hY]; exact isLieAbelian_of_le_soW hW h𝔤⟩

/-- **W1's form `½ tr(XY)` is nondegenerate on `so(W)`**: `⟨Y, Y⟩ = α²` for
`Y = diag(α, −α)`. -/
theorem restrictForm_soW_nondegenerate : (restrictForm L.soW L.bW).Nondegenerate := by
  obtain ⟨f, f', hf, hf', hp⟩ := exists_hypPair_W hW
  have hdim : Module.finrank F L.W = 2 := hW.1
  have hself : ∀ Y : ↥L.soW, restrictForm L.soW L.bW Y Y =
      polar L.QW (L.asW (Y : L.EndW) f) f' ^ 2 := by
    intro Y
    change ⅟(2 : F) • LinearMap.trace F L.W ((Y : L.EndW) * (Y : L.EndW)) = _
    rw [mul_self_of_mem_soW hW hf hf' hp Y.2]
    change ⅟(2 : F) • LinearMap.trace F L.W
      ((polar L.QW (L.asW (Y : L.EndW) f) f' ^ 2) • (1 : Module.End F L.W)) = _
    rw [map_smul, LinearMap.trace_one, hdim, smul_eq_mul, smul_eq_mul]
    push_cast
    rw [mul_comm, mul_assoc, mul_invOf_self, mul_one]
  have hsep : ∀ Y : ↥L.soW, restrictForm L.soW L.bW Y Y = 0 → Y = 0 := fun Y h => by
    rw [hself] at h
    exact Subtype.ext (eq_zero_of_mem_soW_of_polar hW hf hf' hp Y.2 (pow_eq_zero_iff'.mp h).1)
  exact ⟨fun Y h => hsep Y (h Y), fun Y h => hsep Y (h Y)⟩

/-- A self-dual measure for `½ tr(XY)` and `ψ` exists on `so(W)(F)`. -/
theorem exists_isSelfDual_soW (ψ : NontrivialAddChar F) :
    ∃ μ, IsSelfDual μ (restrictForm L.soW L.bW) ψ := by
  have := t2Space_of_moduleTopology F L.EndW
  have : ContinuousSMul F L.EndW := IsModuleTopology.toContinuousSMul F L.EndW
  exact exists_isSelfDual_of_isInducing L.soW.incl.toLinearMap IsInducing.subtypeVal
    Subtype.val_injective _ (restrictForm_soW_nondegenerate hW) ψ

open HypVAux in
/-- For a subalgebra `𝔤 ⊆ so(W)`, every nilpotent orbit of `𝔤` is the zero orbit. -/
theorem nilOrbit_eq_zeroOrbit_of_le_soW (Gx : Subgroup L.EndWˣ) {𝔤 : LieSubalgebra F L.EndW}
    (h𝔤 : 𝔤 ≤ L.soW) (O : NilOrbit Gx 𝔤) : O = zeroOrbit Gx 𝔤 := by
  obtain ⟨f, f', hf, hf', hp⟩ := exists_hypPair_W hW
  induction O using Quotient.inductionOn with
  | h X =>
    obtain ⟨X, hX𝔤, hn⟩ := X
    obtain rfl : X = 0 := eq_zero_of_mem_soW_of_isNilpotent hW hf hf' hp (h𝔤 hX𝔤) hn
    rfl

open HypVAux in
/-- On `𝔤_X = so(W)`, `Σ_O c_O ĵ(O, Y) = c_{0}` (the zero orbit is the only one and
`ĵ(0, ·) = 1`). -/
theorem finsum_jHat_lieCentralizer (ψ : NontrivialAddChar F) {X : L.EndW} (hX : X ∈ L.soW)
    (c : NilOrbit (lieGrpCentralizer L.SOW X) (lieCentralizer L.soW X) → ℂ) {Y : L.EndW}
    (hY : Y ∈ lieCentralizer L.soW X) :
    ∑ᶠ O, c O * jHat (lieGrpCentralizer L.SOW X) (lieCentralizer L.soW X) L.bW ψ O Y =
      c (zeroOrbit _ _) := by
  have hle : lieCentralizer L.soW X ≤ L.soW := inf_le_left
  have hsub : ∀ O : NilOrbit (lieGrpCentralizer L.SOW X) (lieCentralizer L.soW X),
      O = zeroOrbit _ _ := nilOrbit_eq_zeroOrbit_of_le_soW hW _ hle
  have hsd : ∃ μ, IsSelfDual μ (restrictForm (lieCentralizer L.soW X) L.bW) ψ := by
    rw [lieCentralizer_eq_of_le_soW hW le_rfl hX]; exact exists_isSelfDual_soW hW ψ
  rw [finsum_eq_single _ (zeroOrbit _ _) (fun O hO => (hO (hsub O)).elim),
    jHat_zeroOrbit_eq_one _ _ _ ψ hsd (fun Z => isRegularSS_of_le_soW hW hle Z.2) hY, mul_one]

/-- **A locally constant `θ` on `so(W)(F)` is a quasi-character** when `W` is a hyperbolic plane:
`SO(W)(F)` centralizes `so(W)`, and at every `X` the local expansion is `θ(X) ĵ(0, ·)`, with the
zero orbit the only nilpotent orbit of `𝔤_X = so(W)` and `ĵ(0, ·) = 1` (BP §4.1, Lie-algebra
case). -/
theorem isLieQuasiCharacter_soW_of_isLocallyConstant (ψ : NontrivialAddChar F)
    {θ : ↥L.soW → ℂ} (hθ : IsLocallyConstant θ) : IsLieQuasiCharacter L.SOW L.soW L.bW ψ θ := by
  obtain ⟨f, f', hf, hf', hp⟩ := exists_hypPair_W hW
  refine ⟨fun g hg Y Z _ hZ => ?_, fun X _ => ⟨fun _ => θ X, ?_⟩⟩
  · congr 1
    apply Subtype.ext
    rw [hZ, SOW_commute_soW hW hf hf' hp hg Y.2, mul_assoc, Units.mul_inv, mul_one]
  · have hle : lieCentralizer L.soW (X : L.EndW) ≤ L.soW := inf_le_left
    have : Subsingleton (NilOrbit (lieGrpCentralizer L.SOW (X : L.EndW))
        (lieCentralizer L.soW (X : L.EndW))) :=
      ⟨fun a b => (nilOrbit_eq_zeroOrbit_of_le_soW hW _ hle a).trans
        (nilOrbit_eq_zeroOrbit_of_le_soW hW _ hle b).symm⟩
    obtain ⟨U, hU, hUX⟩ := isOpen_induced_iff.mp (hθ.isOpen_fiber (θ X))
    have hXU : (X : L.EndW) ∈ U := by
      have : X ∈ Subtype.val ⁻¹' U := by rw [hUX]; rfl
      exact this
    refine ⟨Set.toFinite _, (fun Y => (X : L.EndW) + Y) ⁻¹' U,
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using hU.mem_nhds hXU), fun Y hYω hYc _ Z hZ => ?_⟩
    rw [finsum_jHat_lieCentralizer hW ψ X.2 _ hYc]
    have : Z ∈ Subtype.val ⁻¹' U := by
      show (Z : L.EndW) ∈ U
      rw [hZ]; exact hYω
    rw [hUX] at this
    exact this

open HypVAux in
/-- **W1's `c_θ(0) = θ(0)`** for a locally constant `θ` on `so(W)(F)`, `W` a hyperbolic plane:
the zero orbit is the only (hence the regular) nilpotent orbit of `so(W)`, and every local
expansion at `0` has coefficient `θ(0)` there (evaluate at `Y = 0`, `ĵ(0, 0) = 1`). -/
theorem cThetaW_zero_of_isLocallyConstant (ψ : NontrivialAddChar F) {θ : ↥L.soW → ℂ}
    (hθ : IsLocallyConstant θ) : L.cThetaW ψ θ 0 = θ 0 := by
  have hle : lieCentralizer L.soW (0 : L.EndW) ≤ L.soW := inf_le_left
  have h0 : (0 : L.EndW) ∈ L.soW := L.soW.zero_mem
  set O := L.orbitH 0
  have hreg : O ∈ NilReg (lieGrpCentralizer L.SOW (0 : L.EndW))
      (lieCentralizer L.soW (0 : L.EndW)) := by
    refine ⟨(Quotient.out O).2.1, (Quotient.out O).2.2, ?_⟩
    have hc : ∀ Z : ↥(lieCentralizer L.soW (0 : L.EndW)),
        Module.finrank F ↥(lieCentralizer (lieCentralizer L.soW (0 : L.EndW)) (Z : L.EndW)) =
          Module.finrank F ↥(lieCentralizer L.soW (0 : L.EndW)) :=
      fun Z => by rw [lieCentralizer_eq_of_le_soW hW hle Z.2]
    rw [lieCentralizer_eq_of_le_soW hW hle (Quotient.out O).2.1]
    unfold lieRank
    simp only [hc, ciInf_const]
  have huniq : ∀ c, HasGermExpansionLie L.SOW L.soW L.bW ψ θ 0 c → c O = θ 0 := by
    rintro c ⟨-, ω, hω, hexp⟩
    have h := hexp 0 (mem_of_mem_nhds hω) (zero_mem _)
      (isRegularSS_of_le_soW hW hle (zero_mem _)) 0 (by simp)
    rw [finsum_jHat_lieCentralizer hW ψ h0 c (zero_mem _),
      ← nilOrbit_eq_zeroOrbit_of_le_soW hW _ hle O] at h
    exact h.symm
  have hE : ∃ c, HasGermExpansionLie L.SOW L.soW L.bW ψ θ 0 c :=
    (isLieQuasiCharacter_soW_of_isLocallyConstant hW ψ hθ).2 0 (isSS_zero F)
  unfold cThetaW germLie
  rw [ite_eq_left_of_eq_true _ _ (eq_true hreg), dite_eq_left_of_eq_true (eq_true hE)]
  exact huniq _ hE.choose_spec

end HypPlane

end LuoDatum

end GSpinGGP
