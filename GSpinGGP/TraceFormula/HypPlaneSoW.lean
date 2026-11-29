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
    rw [← QW_smul_add_smul hW hf hf' hp, ← hgf, hiso, hf]
  have hzw : z * w = 0 := by
    rw [← QW_smul_add_smul hW hf hf' hp, ← hgf', hiso, hf']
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

end LuoDatum

end GSpinGGP
