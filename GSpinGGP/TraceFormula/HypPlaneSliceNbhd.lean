/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentNbhd
import GSpinGGP.TraceFormula.LieScuspSteps
import GSpinGGP.TraceFormula.LieHypW
import GSpinGGP.TraceFormula.ZeroOrbitAux
import GSpinGGP.TraceFormula.LieScuspIntegral
import GSpinGGP.TraceFormula.LiftLie

/-!
# Descent neighbourhoods in the `so(V)`-slice when `W` is a hyperbolic plane

When `W` is a hyperbolic plane, `GSpin(W)` is commutative and central in `G`, so
`A_G = GSpin(W) × Z_V` and `Lie(A_G) = gspin(W) ⊕ F·(0, 1)`: the descent neighbourhoods of
`TraceFormula/DescentNbhd.lean` do not exist (`exp` of `so(W) ⊆ 𝔤⁰` lands in `A_G`).  Instead
one descends to the slice `0 ⊕ so(V)` of `𝔤⁰ = so(W) ⊕ so(V)` (Thesis §12.4 for this case;
Waldspurger 2010 §3.1, §7):

* `exists_sliceNbhd_of_hypW`: a neighbourhood `ω` of `0` in the slice `{X ∈ 𝔤⁰ : X_W = 0}`,
  open and closed in the slice, invariant under `G(F)`, compact modulo conjugation, conjugate into
  any given neighbourhood of `0`, on which `exp` is a homeomorphism onto `Ω₀ ⊆ G(F)` injective
  modulo `A_G(F)`, with `A_G(F)·Ω₀` open, closed and invariant.
* `add_lieUnip_mem_iff_of_slice`: for such an `ω`, `X + N ∈ ω ↔ X ∈ ω` (`X ∈ 𝔭⁰(F)`,
  `N ∈ 𝔲(F)`, both with zero `W`-component).
* The slice map `X ↦ ad⁻¹(0, X)`, `so(V) → 𝔤⁰` (`continuous_toSO_symm_pair_zero`,
  `isClosedEmbedding_toSO_symm_pair_zero`, `toSO_symm_pair_zero_add`).
* `isTestFn_liftLie_slice`, `isVeryCuspidal_liftLie_slice`: for `f` strongly cuspidal,
  `φ(X) = f_ω(ad⁻¹(0, X))` is a very cuspidal function on `so(V)(F)` (the proper parabolic
  subgroups `P_V` of `SO(V)` give the parabolics `GSpin(W) × P_V` of `G`).
* `exists_hypW_veryCuspidal_descent`: the assembled statement (`Ω = A_G(F)·Ω₀` and `φ`).
* `eventually_expA_pair_algebraMap_mem_AG`, `exists_nhds_expA_pair_algebraMap_add_conj`:
  `e^{(w, t·1)} ∈ A_G(F)` for `(w, t) ∈ gspin(W) × F` near `0`, and
  `e^{(w, t·1) + g Y g⁻¹} = e^{(w, t·1)} e^{g Y g⁻¹}` for small `(w, t·1)`, `Y`; their cases
  `t = 0`, `eventually_expA_fst_mem_AG` and `exists_nhds_expA_fst_add_conj`, are used for the
  kernel of `J` (`TraceFormula/HypPlaneKernel.lean`).

The construction is that of `exists_isLieDescentNbhd` with the centre `𝔷` replaced by
`Lie(A_G) = gspin(W) ⊕ F·(0, 1)`: the `W`-component of an element of `𝔤` is fixed by conjugation
(`C⁺(W)` is commutative), so it plays the role of a central coordinate.
-/

noncomputable section

open Topology Filter Module CliffordAlgebra MeasureTheory
open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

variable {F : Type} [NontriviallyNormedField F] [PAdicField F]

namespace GGPData

variable (d : GGPData F)

/-! ## The `W`-component is central when `W` is a hyperbolic plane -/

section Central

/-- `(w, t) ↦ (w, t·1) ∈ C(W) × C(V)`: the coordinate of `Lie(A_G) = gspin(W) ⊕ F·(0, 1)`
(when `W` is a hyperbolic plane), allowing any `w ∈ C(W)`. -/
private def aL (w : CliffordAlgebra d.QW × F) : d.ambient := (w.1, algebraMap F _ w.2)

private theorem cenAlg_eq (v : F × F) :
    d.cenAlg v = ((algebraMap F _ v.1, algebraMap F _ v.2) : d.ambient) := rfl

private theorem aL_eq (w : CliffordAlgebra d.QW × F) :
    d.aL w = ((w.1, 0) : d.ambient) + d.cenAlg (0, w.2) := by
  rw [cenAlg_eq]; refine Prod.ext ?_ ?_ <;> simp [aL]

/-- **Conjugation by `G(F)` fixes even `W`-components** when `W` is a hyperbolic plane
(`C⁺(W)` is commutative, `even_comm_of_finrank_two`). -/
theorem fst_conj_of_hypW (hW : IsHypPlane d.QW) (g : ↥d.G) {Y : d.ambient}
    (hY : Y.1 ∈ evenOdd d.QW 0) :
    (((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient)).1 = Y.1 := by
  have hg : (((g : d.ambientˣ) : d.ambient)).1 ∈ evenOdd d.QW 0 :=
    mem_evenOdd_zero_of_mem_GSpin (d.fst g)
  have h1 : (((g : d.ambientˣ) : d.ambient)).1 * (((g⁻¹ : d.ambientˣ) : d.ambient)).1 = 1 := by
    rw [← Prod.fst_mul, Units.mul_inv]; rfl
  simp only [Prod.fst_mul]
  rw [HypVAux.even_comm_of_finrank_two hW.1 hg hY, mul_assoc, h1, mul_one]

/-- An element of `𝔤` has even `W`-component. -/
theorem fst_mem_evenOdd_of_mem_lie {Y : d.ambient} (hY : Y ∈ d.lie) : Y.1 ∈ evenOdd d.QW 0 := by
  have a := hY.1.1
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule] at a
  exact a

/-- `aL w` commutes with conjugation by `G(F)` when `w` is even. -/
private theorem conj_aL_add (hW : IsHypPlane d.QW) (g : ↥d.G) {w : CliffordAlgebra d.QW × F}
    (hw : w.1 ∈ evenOdd d.QW 0) (Y : d.ambient) :
    ((g : d.ambientˣ) : d.ambient) * (d.aL w + Y) * ((g⁻¹ : d.ambientˣ) : d.ambient) =
      d.aL w + ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) := by
  have h1 : ((g : d.ambientˣ) : d.ambient) * d.aL w * ((g⁻¹ : d.ambientˣ) : d.ambient) =
      d.aL w := by
    refine Prod.ext (d.fst_conj_of_hypW hW g hw) ?_
    have h2 : (((g : d.ambientˣ) : d.ambient)).2 * (((g⁻¹ : d.ambientˣ) : d.ambient)).2 = 1 := by
      rw [← Prod.snd_mul, Units.mul_inv]; rfl
    simp only [Prod.snd_mul, aL]
    rw [← Algebra.commutes, mul_assoc, h2, mul_one]
  rw [mul_add, add_mul, h1]

/-- `aL w` commutes with every element of `𝔤` when `w` is even. -/
private theorem aL_commute (hW : IsHypPlane d.QW) {w : CliffordAlgebra d.QW × F}
    (hw : w.1 ∈ evenOdd d.QW 0) {Y : d.ambient} (hY : Y ∈ d.lie) : Commute (d.aL w) Y := by
  refine Prod.ext ?_ ?_
  · exact HypVAux.even_comm_of_finrank_two hW.1 hw (d.fst_mem_evenOdd_of_mem_lie hY)
  · exact Algebra.commutes _ _

/-- The `V`-scalar coordinate of `aL w + X` is `w.2` for `X ∈ 𝔤⁰`. -/
private theorem cenCoord_snd_aL_add {w : CliffordAlgebra d.QW × F} {X : d.ambient}
    (hX : X ∈ d.lie0) : (d.cenCoord (d.aL w + X)).2 = w.2 := by
  have hadd : ∀ A B : d.ambient, d.cenCoord (A + B) = d.cenCoord A + d.cenCoord B := by
    intro A B; unfold cenCoord; rw [trPair_add, mul_add]
  rw [aL_eq, add_assoc, hadd, d.cenCoord_cenAlg_add hX, Prod.snd_add]
  have h0 : (d.cenCoord ((w.1, 0) : d.ambient)).2 = 0 := by
    unfold cenCoord
    rw [Prod.snd_mul]
    have : (d.trPair ((w.1, 0) : d.ambient)).2 = 0 := by
      show (LinearMap.trace F _ ∘ₗ LinearMap.mul F _) (0 : CliffordAlgebra d.QV) = 0
      exact map_zero _
    rw [this, mul_zero]
  rw [h0, zero_add]

/-- **The slice decomposition**: for `Y ∈ 𝔤`, `Y = aL (Y_W, t) + (0, Y_V − t)` with `t` the
`V`-scalar coordinate of `Y` and `(0, Y_V − t) ∈ 𝔤⁰`. -/
private theorem slice_decomp {Y : d.ambient} (hY : Y ∈ d.lie) :
    ((0, Y.2 - algebraMap F _ (d.cenCoord Y).2) : d.ambient) ∈ d.lie0 ∧
      Y = d.aL (Y.1, (d.cenCoord Y).2) + ((0, Y.2 - algebraMap F _ (d.cenCoord Y).2) : d.ambient) := by
  have h := d.sub_cenAlg_cenCoord_mem_lie0 hY
  refine ⟨⟨(soSub d.QW).zero_mem, ?_⟩, ?_⟩
  · have := h.2
    simpa [cenAlg_eq] using this
  · refine Prod.ext ?_ ?_ <;> simp [aL]

end Central

/-! ## Exponentials of `Lie(A_G)` -/

section ExpAG

private theorem continuous_aL : Continuous d.aL := by
  have h : Continuous (algebraMap F (CliffordAlgebra d.QV)) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F (CliffordAlgebra d.QV))
  exact _root_.continuous_fst.prodMk (h.comp _root_.continuous_snd)

/-- **`e^{(w, t)} ∈ A_G(F)` for `(w, t) ∈ gspin(W) × F` near `0`** when `W` is a hyperbolic
plane: `e^w ∈ GSpin(W)(F) = A_{GSpin(W)}(F)` (`exists_nhds_expA_mem_GSpin`) and `e^t` is a
nonzero scalar. -/
private theorem eventually_expA_aL_mem_AG (hW : IsHypPlane d.QW) :
    ∀ᶠ w in 𝓝 (0 : CliffordAlgebra d.QW × F), w.1 ∈ gspin d.QW →
      ∃ a ∈ d.AG, ((a : d.ambientˣ) : d.ambient) = expA F (d.aL w) := by
  obtain ⟨U₁, hU₁, h₁⟩ := MovedPart.exists_nhds_expA_mem_GSpin (F := F) d.QW
  have hamb : ∀ᶠ w in 𝓝 (0 : CliffordAlgebra d.QW × F),
      (expA F (d.aL w)).1 = expA F (d.aL w).1 ∧ (expA F (d.aL w)).2 = expA F (d.aL w).2 := by
    have hc : Tendsto d.aL (𝓝 0) (𝓝 0) := by
      have := (d.continuous_aL).tendsto 0
      rwa [show d.aL 0 = 0 by simp [aL]] at this
    exact hc.eventually (eventually_expA_ambient d)
  have hmap : ∀ᶠ t in 𝓝 (0 : F),
      algebraMap F (CliffordAlgebra d.QV) (expA F t) = expA F (algebraMap F _ t) :=
    eventually_map_expA (F := F) (A := F) (B := CliffordAlgebra d.QV)
      (Algebra.linearMap F (CliffordAlgebra d.QV))
      (fun X n => map_pow (algebraMap F (CliffordAlgebra d.QV)) X n)
  have hne : ∀ᶠ t in 𝓝 (0 : F), expA F t ≠ 0 := by
    have h1 := continuousAt_expA_at_zero F (A := F)
    have : expA F (0 : F) = 1 := expA_zero_eq_one F
    exact h1.eventually_ne (by rw [this]; exact one_ne_zero)
  have hsnd := (_root_.continuous_snd.tendsto (0 : CliffordAlgebra d.QW × F)).eventually (hmap.and hne)
  have hfst := (_root_.continuous_fst.tendsto (0 : CliffordAlgebra d.QW × F)).eventually_mem hU₁
  filter_upwards [hamb, hsnd, hfst] with w hw ht hw1 hwg
  obtain ⟨g, hg⟩ := h₁ w.1 hw1 hwg
  refine ⟨d.pair (g, scalarGSpin d.QV (Units.mk0 _ ht.2)), ⟨(g, _), ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · show g ∈ splitCentralGSpin d.QW
    unfold splitCentralGSpin
    rw [ite_eq_left_of_eq_true _ _ (eq_true hW)]; trivial
  · exact scalarGSpin_mem_splitCentralGSpin d.QV _
  · refine Prod.ext ?_ ?_
    · rw [hw.1]; exact hg
    · rw [hw.2]
      show algebraMap F (CliffordAlgebra d.QV) (expA F w.2) = _
      exact ht.1

/-- **`e^{aL w + X} = e^{aL w} e^X`** for `w` even, `aL w` small and `X` conjugate to a small
element of `𝔤` (`aL w` commutes with `𝔤` and with `G(F)`). -/
private theorem exists_nhds_expA_aL_add_conj (hW : IsHypPlane d.QW) :
    ∃ U ∈ 𝓝 (0 : d.ambient), ∀ w : CliffordAlgebra d.QW × F, w.1 ∈ evenOdd d.QW 0 →
      d.aL w ∈ U → ∀ (h : ↥d.G), ∀ Y ∈ U, Y ∈ d.lie →
        expA F (d.aL w + ((h : d.ambientˣ) : d.ambient) * Y * ((h⁻¹ : d.ambientˣ) : d.ambient)) =
          expA F (d.aL w) *
            expA F (((h : d.ambientˣ) : d.ambient) * Y * ((h⁻¹ : d.ambientˣ) : d.ambient)) := by
  obtain ⟨U, hU, hadd⟩ := expA_add_of_commute F (A := d.ambient)
  refine ⟨U, hU, fun w hw hwU h Y hY hYl => ?_⟩
  rw [← d.conj_aL_add hW h hw, expA_conj_G d h, hadd _ hwU _ hY (d.aL_commute hW hw hYl),
    expA_conj_G d h]
  have hc : Commute ((h : d.ambientˣ) : d.ambient) (expA F (d.aL w)) := by
    refine commute_expA_of_commute (F := F) ?_
    have := d.conj_aL_add hW h hw 0
    rw [add_zero, mul_zero, zero_mul, add_zero] at this
    calc ((h : d.ambientˣ) : d.ambient) * d.aL w
        = ((h : d.ambientˣ) : d.ambient) * d.aL w * ((h⁻¹ : d.ambientˣ) : d.ambient) *
            ((h : d.ambientˣ) : d.ambient) := by simp [mul_assoc]
      _ = d.aL w * ((h : d.ambientˣ) : d.ambient) := by rw [this]
  simp only [← mul_assoc, hc.eq]

end ExpAG

/-! ## Injectivity of `exp` modulo `A_G(F)` on the slice -/

section Core

variable {d} {ω₁ : Set d.ambient} {Ω₁ : Set ↥d.G} (e₁ : ↥ω₁ ≃ₜ ↥Ω₁)
  (he₁ : ∀ X : ↥ω₁, ((((e₁ X : ↥Ω₁) : ↥d.G) : d.ambientˣ) : d.ambient) = expA F (X : d.ambient))
include he₁

/-- **`exp` is injective modulo `A_G(F)` on small elements of the slice** (`W` a hyperbolic
plane).  If `X, X' ∈ 𝔤⁰` have zero `W`-component and `e^X = a e^{X'}` with `a ∈ A_G(F)`, then the
`W`-component of `a` is `1`, so `a = (1, c)` with `c` a scalar; the traces of left multiplication
on `C(V)` force `c` close to `1`, so `c = e^t` with `t` small, and `X = (0, t) + X'` by injectivity
of `exp` on `ω₁`; then `(0, t) ∈ 𝔷 ∩ 𝔤⁰ = 0`. -/
private theorem eq_of_expA_eq_mul_AG_slice (hW : IsHypPlane d.QW)
    (hω₁inv : ∀ g : ↥d.G, ∀ X ∈ ω₁,
      ((g : d.ambientˣ) : d.ambient) * X * ((g⁻¹ : d.ambientˣ) : d.ambient) ∈ ω₁)
    {O : Set d.ambient} (hO : ∀ Y ∈ O, Y ∈ d.lie → Y ∈ ω₁)
    {V : Set d.ambient} (hVO : ∀ v ∈ V, ∀ v' ∈ V, v + v' ∈ O)
    {U : Set d.ambient} (hU : ∀ w : CliffordAlgebra d.QW × F, w.1 ∈ evenOdd d.QW 0 →
      d.aL w ∈ U → ∀ (h : ↥d.G), ∀ Y ∈ U, Y ∈ d.lie →
        expA F (d.aL w + ((h : d.ambientˣ) : d.ambient) * Y * ((h⁻¹ : d.ambientˣ) : d.ambient)) =
          expA F (d.aL w) *
            expA F (((h : d.ambientˣ) : d.ambient) * Y * ((h⁻¹ : d.ambientˣ) : d.ambient)))
    {Ua : Set d.ambient} (hUa : ∀ Y ∈ Ua, (expA F Y).1 = expA F Y.1)
    {WFt : Set F} (hWFt : ∀ t ∈ WFt, d.aL (0, t) ∈ V ∧ d.aL (0, t) ∈ U ∧
      expA F (d.aL (0, t)) = ((1 : CliffordAlgebra d.QW), algebraMap F _ (expA F t)))
    {Uc : Set F} (hUc : ∀ c ∈ Uc, ∃ t ∈ WFt, expA F t = c)
    {N : Set F} (hN : ∀ p ∈ N, ∀ q ∈ N, ∀ c : F, p = c * q → c ∈ Uc)
    {X X' : d.ambient} (hX0 : X ∈ d.lie0) (hX'0 : X' ∈ d.lie0) (hX1 : X ∈ ω₁)
    (hXT : ∃ (g : ↥d.G) (Y : d.ambient), Y ∈ Ua ∧ Y.1 = 0 ∧ (d.trPair (expA F Y)).2 ∈ N ∧
      X = ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient))
    (hX' : ∃ (h : ↥d.G) (Y : d.ambient), Y ∈ V ∧ Y ∈ U ∧ Y ∈ Ua ∧ Y.1 = 0 ∧
      (d.trPair (expA F Y)).2 ∈ N ∧ Y ∈ d.lie ∧
      X' = ((h : d.ambientˣ) : d.ambient) * Y * ((h⁻¹ : d.ambientˣ) : d.ambient))
    {a : ↥d.G} (ha : a ∈ d.AG)
    (heq : expA F X = ((a : d.ambientˣ) : d.ambient) * expA F X') : X = X' := by
  obtain ⟨g, Y, hYa, hY1, hYN, hXY⟩ := hXT
  obtain ⟨h, Y', hY'V, hY'U, hY'a, hY'1, hY'N, hY'l, hXY'⟩ := hX'
  -- the `W`-components of `e^X`, `e^{X'}` are `1`
  have hW1 : ∀ (k : ↥d.G) (Z : d.ambient), Z ∈ Ua → Z.1 = 0 →
      (expA F (((k : d.ambientˣ) : d.ambient) * Z * ((k⁻¹ : d.ambientˣ) : d.ambient))).1 = 1 := by
    intro k Z hZa hZ1
    rw [expA_conj_G d k, d.fst_conj_of_hypW hW k (by
      rw [hUa Z hZa, hZ1, expA_zero_eq_one F]
      simpa using mem_evenOdd_zero_of_mem_GSpin (1 : GSpin d.QW)), hUa Z hZa, hZ1,
      expA_zero_eq_one F]
  have hX1' := hW1 g Y hYa hY1
  have hX'1 := hW1 h Y' hY'a hY'1
  rw [← hXY] at hX1'
  rw [← hXY'] at hX'1
  -- `a = (1, c)`
  obtain ⟨⟨a₁, a₂⟩, ⟨-, ha₂⟩, rfl⟩ := ha
  have ha₁ : ((a₁ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = 1 := by
    have := congrArg Prod.fst heq
    rw [hX1', Prod.fst_mul, hX'1, mul_one] at this
    exact this.symm
  have ha₂' : a₂ ∈ (scalarGSpin d.QV).range := by
    have : splitCentralGSpin d.QV = (scalarGSpin d.QV).range := by
      have hV : ¬ IsHypPlane d.QV := d.not_isHypPlane_luoOf_QV hW
      unfold splitCentralGSpin
      rw [ite_eq_right_of_eq_false _ _ (eq_false hV)]
    rw [← this]; exact ha₂
  obtain ⟨c, rfl⟩ := ha₂'
  have hval : (((d.pair (a₁, scalarGSpin d.QV c) : ↥d.G) : d.ambientˣ) : d.ambient) =
      d.cenAlg (1, (c : F)) := by
    refine Prod.ext ?_ ?_
    · show ((a₁ : (CliffordAlgebra d.QW)ˣ) : CliffordAlgebra d.QW) = algebraMap F _ 1
      rw [ha₁, map_one]
    · rfl
  -- `c` is close to `1`
  have hτX : (d.trPair (expA F X)).2 ∈ N := by rw [hXY, expA_conj_G d g, trPair_conj]; exact hYN
  have hτX' : (d.trPair (expA F X')).2 ∈ N := by
    rw [hXY', expA_conj_G d h, trPair_conj]; exact hY'N
  obtain ⟨t, htW, het⟩ := hUc _ (hN _ hτX _ hτX' (c : F) (by
    rw [heq, hval, trPair_cenAlg_mul, Prod.snd_mul]))
  obtain ⟨htV, htU, htexp⟩ := hWFt t htW
  have hez : expA F (d.aL (0, t)) =
      (((d.pair (a₁, scalarGSpin d.QV c) : ↥d.G) : d.ambientˣ) : d.ambient) := by
    rw [htexp, hval, het]
    rfl
  have h0even : ((0, t) : CliffordAlgebra d.QW × F).1 ∈ evenOdd d.QW 0 := zero_mem _
  have hsplit : expA F (d.aL (0, t) + X') = expA F (d.aL (0, t)) * expA F X' := by
    rw [hXY']; exact hU (0, t) h0even htU h Y' hY'U hY'l
  have haL : d.aL (0, t) = d.cenAlg (0, t) := by
    rw [cenAlg_eq]; refine Prod.ext ?_ ?_ <;> simp [aL]
  have hmem : d.aL (0, t) + X' ∈ ω₁ := by
    rw [hXY', ← d.conj_aL_add hW h h0even]
    refine hω₁inv h _ (hO _ (hVO _ htV _ hY'V) (add_mem ?_ hY'l))
    rw [haL]; exact d.cenAlg_mem_lie _
  have hinj : X = d.aL (0, t) + X' := by
    have := e₁.injective (a₁ := ⟨X, hX1⟩) (a₂ := ⟨_, hmem⟩)
      (Subtype.ext (Subtype.ext (Units.ext (by rw [he₁, he₁, heq, hsplit, hez]))))
    exact congrArg Subtype.val this
  have hz0 : d.cenAlg (0, t) ∈ d.lie0 := by
    have e : d.cenAlg (0, t) = X - X' := by rw [hinj, haL]; abel
    rw [e]; exact sub_mem hX0 hX'0
  rw [hinj, haL, d.cenAlg_eq_zero_of_mem_lie0 hz0, zero_add]

end Core

/-! ## The construction -/

section Construction

/-- **Descent neighbourhoods in the slice `0 ⊕ so(V)` when `W` is a hyperbolic plane**
(Thesis §12.4; Waldspurger 2010 §3.1 at `x = 1`).  For every neighbourhood `ω₀` of `0` there are
`ω ⊆ 𝔤⁰(F)` and `Ω₀ ⊆ G(F)` with: every `X ∈ ω` has zero `W`-component; `ω` is open in the slice
`{X ∈ 𝔤⁰ : X_W = 0}` and closed; `0 ∈ ω`; `ω` is invariant under `G(F)` and compact modulo
conjugation; `exp` is a homeomorphism of `ω` onto `Ω₀`; two elements of `Ω₀` that differ by an
element of `A_G(F)` are equal; `A_G(F)·Ω₀` is open, closed, invariant and `A_G(F)`-stable; and
every element of `ω` is conjugate into `ω₀`.

Construction (as in `exists_isLieDescentNbhd`, with `𝔷` replaced by
`Lie(A_G) = gspin(W) ⊕ F·(0, 1)`): a good neighbourhood `ω₁` (`waldspurger_goodNbhd_one`) for
injectivity of `exp`, a smaller good neighbourhood `ω₂ ⊆ S^{G(F)}` with `S` small with respect to
`ω₁`, and `ω = {X ∈ 𝔤⁰ : X_W = 0, (w, t·1) + X ∈ ω₂ for some small (w, t)}`.  The `W`-component
and the `V`-scalar coordinate are invariant under conjugation (`fst_conj_of_hypW`,
`cenCoord_conj`), `e^{(w, t·1)} ∈ A_G(F)` (`GSpin(W)` is central), and injectivity modulo `A_G(F)`
is `eq_of_expA_eq_mul_AG_slice`. -/
theorem exists_sliceNbhd_of_hypW (hW : IsHypPlane d.QW) {ω₀ : Set d.ambient}
    (hω₀ : ω₀ ∈ 𝓝 (0 : d.ambient)) :
    ∃ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      (∀ X ∈ ω, ((X : ↥d.lieZero) : d.ambient).1 = 0) ∧
      (∃ U : Set ↥d.lieZero, IsOpen U ∧ ω = {X | ((X : ↥d.lieZero) : d.ambient).1 = 0} ∩ U) ∧
      IsClosed ω ∧ (0 : ↥d.lieZero) ∈ ω ∧
      (∀ (g : ↥d.G) (X : ↥d.lieZero), X ∈ ω → d.adLie0 g X ∈ ω) ∧
      (∃ Γ : Set ↥d.lieZero, IsCompact Γ ∧ ∀ X ∈ ω, ∃ g : ↥d.G, ∃ Y ∈ Γ, X = d.adLie0 g Y) ∧
      (∃ e : ↥ω ≃ₜ ↥Ω₀, ∀ X : ↥ω,
        ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
          expA F ((X : ↥d.lieZero) : d.ambient)) ∧
      (∀ g ∈ Ω₀, ∀ g' ∈ Ω₀, ∀ a ∈ d.AG, g = a * g' → g = g') ∧
      IsInvariantClopen d ((d.AG : Set ↥d.G) * Ω₀) ∧
      d.IsConjSmall ω₀ ω := by
  have := isTopologicalRing_of_moduleTopology F d.ambient
  -- the injectivity domain `ω₁` and the neighbourhoods chosen relative to it
  obtain ⟨ω₁, Ω₁, -, h0ω₁, hω₁o, -, hω₁inv, ⟨Γ₁, -, hΓ₁, hω₁Γ⟩, -, -, -, ⟨e₁, he₁⟩, -⟩ :=
    waldspurger_goodNbhd_one d Filter.univ_mem
  obtain ⟨O, hO, hOω₁⟩ := d.exists_nhds_of_isOpen_lie hω₁o h0ω₁
  obtain ⟨V, hV0, hVO⟩ := exists_nhds_zero_half hO
  obtain ⟨U, hU0, hU⟩ := d.exists_nhds_expA_aL_add_conj hW
  obtain ⟨Ua, hUa0, hUa⟩ := (eventually_expA_ambient d).exists_mem
  have hcaL : Tendsto d.aL (𝓝 0) (𝓝 0) := by
    have := d.continuous_aL.tendsto 0
    rwa [show d.aL 0 = 0 by simp [aL]] at this
  -- the parameters `(w, t)` of `Lie(A_G)`
  set WF : Set (CliffordAlgebra d.QW × F) := {w | d.aL w ∈ V ∧ d.aL w ∈ U ∧
    (w.1 ∈ gspin d.QW → ∃ a ∈ d.AG, ((a : d.ambientˣ) : d.ambient) = expA F (d.aL w))}
  have hWF : WF ∈ 𝓝 (0 : CliffordAlgebra d.QW × F) := by
    filter_upwards [hcaL (inter_mem hV0 hU0), d.eventually_expA_aL_mem_AG hW] with w hw hw'
    exact ⟨hw.1, hw.2, hw'⟩
  obtain ⟨K, hK0, hKWF, hK⟩ := local_compact_nhds hWF
  -- the scalar parameters, for injectivity
  have hmap : ∀ᶠ t in 𝓝 (0 : F),
      algebraMap F (CliffordAlgebra d.QV) (expA F t) = expA F (algebraMap F _ t) :=
    eventually_map_expA (F := F) (A := F) (B := CliffordAlgebra d.QV)
      (Algebra.linearMap F (CliffordAlgebra d.QV))
      (fun X n => map_pow (algebraMap F (CliffordAlgebra d.QV)) X n)
  have hct : Tendsto (fun t : F => d.aL (0, t)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun t : F => d.aL (0, t) :=
      d.continuous_aL.comp (continuous_const.prodMk continuous_id)
    have := hc.tendsto 0
    rwa [show d.aL (0, 0) = 0 by simp [aL]] at this
  set WFt : Set F := {t | d.aL (0, t) ∈ V ∧ d.aL (0, t) ∈ U ∧
    expA F (d.aL (0, t)) = ((1 : CliffordAlgebra d.QW), algebraMap F _ (expA F t))}
  have hWFt : WFt ∈ 𝓝 (0 : F) := by
    filter_upwards [hct (inter_mem (inter_mem hV0 hU0) hUa0), hmap] with t ht ht'
    refine ⟨ht.1.1, ht.1.2, Prod.ext ?_ ?_⟩
    · rw [(hUa _ ht.2).1]
      show expA F (0 : CliffordAlgebra d.QW) = 1
      exact expA_zero_eq_one F
    · rw [(hUa _ ht.2).2]
      exact ht'.symm
  set Uc : Set F := {c | ∃ t ∈ WFt, expA F t = c}
  have hUc : Uc ∈ 𝓝 (1 : F) := by
    obtain ⟨log, hlc, hl1, hlog⟩ := exists_logA F (A := F)
    filter_upwards [hlog, hlc.preimage_mem_nhds (by rwa [hl1])] with c hc hcW
    exact ⟨log c, hcW, hc⟩
  obtain ⟨N, hN0, hN⟩ :=
    exists_mem_nhds_eq_mul_imp_mem (cast_finrank_cliffordAlgebra_ne_zero d.QV) hUc
  set T : Set d.ambient := {Y | (d.trPair (expA F Y)).2 ∈ N}
  have hT : T ∈ 𝓝 (0 : d.ambient) := by
    have hc : ContinuousAt (fun Y => (d.trPair (expA F Y)).2) 0 :=
      _root_.continuous_snd.continuousAt.comp
        (d.continuous_trPair.continuousAt.comp (continuousAt_expA_at_zero F))
    refine hc.preimage_mem_nhds ?_
    rw [expA_zero_eq_one F]
    show N ∈ 𝓝 (cliffTrace d.QV 1)
    rw [cliffTrace_one]
    exact hN0
  set P : Set d.ambient := V ∩ U ∩ T ∩ ω₀ ∩ O ∩ Ua
  have hP : P ∈ 𝓝 (0 : d.ambient) :=
    inter_mem (inter_mem (inter_mem (inter_mem (inter_mem hV0 hU0) hT) hω₀) hO) hUa0
  -- the coordinate `Y ↦ (Y_W, t)` of `Lie(A_G)`
  set cw : d.ambient → CliffordAlgebra d.QW × F := fun Y => (Y.1, (d.cenCoord Y).2)
  have hcw : Continuous cw :=
    _root_.continuous_fst.prodMk (_root_.continuous_snd.comp d.continuous_cenCoord)
  have hcw0 : cw 0 = 0 := by simp [cw, d.cenCoord_zero]
  set S : Set d.ambient := {Y | cw Y ∈ K ∧ Y - d.aL (cw Y) ∈ P}
  have hS : S ∈ 𝓝 (0 : d.ambient) := by
    refine (inter_mem ?_ ?_ : {Y : d.ambient | cw Y ∈ K} ∩
      {Y | Y - d.aL (cw Y) ∈ P} ∈ 𝓝 (0 : d.ambient))
    · exact hcw.continuousAt.preimage_mem_nhds (by rwa [hcw0])
    · refine (continuous_id.sub (d.continuous_aL.comp hcw)).continuousAt.preimage_mem_nhds ?_
      change _ ∈ 𝓝 ((0 : d.ambient) - d.aL (cw 0))
      rw [hcw0, show d.aL 0 = 0 by simp [aL], sub_zero]
      exact hP
  -- the small good neighbourhood `ω₂ ⊆ S^{G(F)}`
  obtain ⟨ω₂, Ω₂, hω₂lie, h0ω₂, hω₂o, hω₂c, hω₂inv, ⟨Γ₂, -, hΓ₂, hω₂Γ⟩, hΩ₂o, hΩ₂c, hΩ₂inv,
    ⟨e₂, he₂⟩, hsmall₂⟩ := waldspurger_goodNbhd_one d hS
  -- the `W`-component of `aL w + X` (`X_W = 0`) is `w`, hence even when `aL w + X ∈ 𝔤`
  have hfst : ∀ {w : CliffordAlgebra d.QW × F} {X : d.ambient}, X.1 = 0 → d.aL w + X ∈ ω₂ →
      w.1 ∈ gspin d.QW := by
    intro w X hX1 h
    have := (hω₂lie h).1
    simpa [aL, hX1] using this
  have heven : ∀ {w : CliffordAlgebra d.QW × F}, w.1 ∈ gspin d.QW → w.1 ∈ evenOdd d.QW 0 := by
    intro w hw
    have a := hw.1
    rw [← Subalgebra.mem_toSubmodule, even_toSubmodule] at a
    exact a
  have hrep : ∀ {w : CliffordAlgebra d.QW × F} {X : d.ambient}, X ∈ d.lie0 → X.1 = 0 →
      d.aL w + X ∈ ω₂ →
      ∃ (h : ↥d.G) (Y : d.ambient), Y ∈ P ∧ Y ∈ d.lie0 ∧ Y.1 = 0 ∧
        X = ((h : d.ambientˣ) : d.ambient) * Y * ((h⁻¹ : d.ambientˣ) : d.ambient) := by
    intro w X hX hX1 hwX
    have hwe := heven (hfst hX1 hwX)
    obtain ⟨h, Y', hY'S, hEq⟩ := hsmall₂ _ hwX
    have hY'l : Y' ∈ d.lie := by
      have := d.conj_mem_lie h⁻¹ (hω₂lie hwX)
      rw [hEq] at this
      simpa [mul_assoc] using this
    have hcw' : cw Y' = w := by
      refine Prod.ext ?_ ?_
      · show Y'.1 = w.1
        have h1 := d.fst_conj_of_hypW hW h (d.fst_mem_evenOdd_of_mem_lie hY'l)
        rw [← hEq] at h1
        rw [← h1]; simp [aL, hX1]
      · show (d.cenCoord Y').2 = w.2
        rw [← d.cenCoord_conj h Y', ← hEq, d.cenCoord_snd_aL_add hX]
    have hY : Y' - d.aL w ∈ P := by rw [← hcw']; exact hY'S.2
    have hXY : X = ((h : d.ambientˣ) : d.ambient) * (Y' - d.aL w) *
        ((h⁻¹ : d.ambientˣ) : d.ambient) := by
      have h2 := d.conj_aL_add hW h hwe (Y' - d.aL w)
      rw [show d.aL w + (Y' - d.aL w) = Y' by abel, ← hEq] at h2
      exact add_left_cancel h2
    have hY0 : Y' - d.aL w ∈ d.lie0 := by
      have := d.conj_mem_lie0 h⁻¹ hX
      rw [hXY] at this
      simpa [mul_assoc] using this
    have hY1 : (Y' - d.aL w).1 = 0 := by
      have h1 := d.fst_conj_of_hypW hW h (Y := Y' - d.aL w) (by
        rw [Prod.fst_sub]
        exact sub_mem (d.fst_mem_evenOdd_of_mem_lie hY'l) hwe)
      rw [← hXY, hX1] at h1
      exact h1.symm
    exact ⟨h, _, hY, hY0, hY1, hXY⟩
  set ω : Set ↥d.lieZero := {X | ((X : ↥d.lieZero) : d.ambient).1 = 0 ∧
    ∃ w ∈ K, d.aL w + ((X : ↥d.lieZero) : d.ambient) ∈ ω₂} with hωdef
  have hsub : ∀ X ∈ ω, ((X : ↥d.lieZero) : d.ambient) ∈ ω₁ := by
    rintro X ⟨hX1, w, -, hwX⟩
    obtain ⟨h, Y, hYP, hY0, -, hXY⟩ := hrep X.2 hX1 hwX
    rw [hXY]
    exact hω₁inv h _ (hOω₁ _ hYP.1.2 (d.lie0_le_lie hY0))
  have hsplit : ∀ {w : CliffordAlgebra d.QW × F} {X : d.ambient}, X ∈ d.lie0 → X.1 = 0 →
      w ∈ K → d.aL w + X ∈ ω₂ →
      ∃ b ∈ d.AG, expA F (d.aL w + X) = ((b : d.ambientˣ) : d.ambient) * expA F X := by
    intro w X hX hX1 hwK hwX
    have hwg := hfst hX1 hwX
    obtain ⟨h, Y, hYP, hY0, -, rfl⟩ := hrep hX hX1 hwX
    obtain ⟨-, hwU, hwa⟩ := hKWF hwK
    obtain ⟨b, hb, hbv⟩ := hwa hwg
    exact ⟨b, hb, by rw [hbv]; exact hU w (heven hwg) hwU h Y hYP.1.1.1.1.2 (d.lie0_le_lie hY0)⟩
  -- `exp : ω → G(F)` is an embedding (the restriction of `e₁`)
  let ι : ↥ω → ↥ω₁ := fun X => ⟨((X : ↥d.lieZero) : d.ambient), hsub X X.2⟩
  let f : ↥ω → ↥d.G := fun X => (e₁ (ι X) : ↥d.G)
  have hfval : ∀ X : ↥ω, (((f X : ↥d.G) : d.ambientˣ) : d.ambient) =
      expA F ((X : ↥d.lieZero) : d.ambient) := fun X => he₁ (ι X)
  have hf : Topology.IsEmbedding f := by
    have h2 : Topology.IsEmbedding (fun X : ↥ω => ((X : ↥d.lieZero) : d.ambient)) :=
      Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
    have hι : Topology.IsEmbedding ι := (Topology.IsEmbedding.subtypeVal.of_comp_iff).1 h2
    exact Topology.IsEmbedding.subtypeVal.comp (e₁.isEmbedding.comp hι)
  -- the projection `{X : ∃ w ∈ K, aL w + X ∈ ω₂}` is open, and closed (`K` compact)
  have haL_lie : ∀ w : CliffordAlgebra d.QW × F, w.1 ∈ gspin d.QW → d.aL w ∈ d.lie :=
    fun w hw => ⟨hw, (d.cenAlg_mem_lie (0, w.2)).2⟩
  set Upr : Set ↥d.lieZero := {X | ∃ w ∈ K, d.aL w + ((X : ↥d.lieZero) : d.ambient) ∈ ω₂}
  have hUpr_o : IsOpen Upr := by
    have e : Upr = ⋃ (w) (hw : w ∈ K ∧ w.1 ∈ gspin d.QW),
        (fun X : ↥d.lieZero => (⟨d.aL w + X, add_mem (haL_lie w hw.2)
          (d.lieZero_le_lie X.2)⟩ : ↥d.lie)) ⁻¹' (Subtype.val ⁻¹' ω₂) := by
      ext X
      simp only [Upr, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, exists_prop]
      constructor
      · rintro ⟨w, hwK, hwX⟩
        refine ⟨w, ⟨hwK, ?_⟩, hwX⟩
        have h1 := (hω₂lie hwX).1
        have h2 : ((X : ↥d.lieZero) : d.ambient).1 ∈ gspin d.QW := (d.lieZero_le_lie X.2).1
        have : w.1 = (d.aL w + ((X : ↥d.lieZero) : d.ambient)).1 -
            ((X : ↥d.lieZero) : d.ambient).1 := by simp [aL]
        rw [this]; exact sub_mem h1 h2
      · rintro ⟨w, ⟨hwK, -⟩, hwX⟩
        exact ⟨w, hwK, hwX⟩
    rw [e]
    refine isOpen_iUnion fun w => isOpen_iUnion fun hw => hω₂o.preimage ?_
    have hc : Continuous fun X : ↥d.lieZero => d.aL w + ((X : ↥d.lieZero) : d.ambient) :=
      continuous_const.add continuous_subtypeVal
    exact hc.subtype_mk _
  have hUpr_c : IsClosed Upr := by
    have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
    have e : Upr = Prod.snd '' {p : ↥K × ↥d.lieZero |
        d.aL (p.1 : CliffordAlgebra d.QW × F) + ((p.2 : ↥d.lieZero) : d.ambient) ∈ ω₂} := by
      ext X
      constructor
      · rintro ⟨w, hw, hX⟩; exact ⟨(⟨w, hw⟩, X), hX, rfl⟩
      · rintro ⟨⟨w, X'⟩, hX', rfl⟩; exact ⟨w, w.2, hX'⟩
    rw [e]
    exact isClosedMap_snd_of_compactSpace _ ((isClosed_of_subset_lieSubalgebra d d.lie hω₂lie hω₂c).preimage
      (((d.continuous_aL.comp continuous_subtypeVal).comp _root_.continuous_fst).add
        (continuous_subtypeVal.comp _root_.continuous_snd)))
  have hslice_c : IsClosed {X : ↥d.lieZero | ((X : ↥d.lieZero) : d.ambient).1 = 0} :=
    isClosed_eq (_root_.continuous_fst.comp continuous_subtypeVal) continuous_const
  refine ⟨ω, Set.range f, fun X hX => hX.1, ⟨Upr, hUpr_o, rfl⟩, hslice_c.inter hUpr_c,
    ⟨rfl, 0, mem_of_mem_nhds hK0, by
      show d.aL 0 + ((0 : ↥d.lieZero) : d.ambient) ∈ ω₂
      rw [show d.aL 0 = 0 by simp [aL]]; simpa using h0ω₂⟩, ?_, ?_,
    ⟨hf.toHomeomorph, hfval⟩, ?_, ?_, ?_⟩
  · -- invariance
    rintro g X ⟨hX1, w, hwK, hwX⟩
    have hwe := heven (hfst hX1 hwX)
    refine ⟨?_, w, hwK, ?_⟩
    · rw [coe_adLie0]
      have := d.fst_conj_of_hypW hW g (Y := ((X : ↥d.lieZero) : d.ambient))
        (by rw [hX1]; exact zero_mem _)
      rw [hX1] at this
      exact this
    · rw [coe_adLie0]
      have := hω₂inv g _ hwX
      rw [d.conj_aL_add hW g hwe] at this
      exact this
  · -- compact modulo conjugation
    refine ⟨Subtype.val ⁻¹' Γ₁,
      d.isClosed_lieZero.isClosedEmbedding_subtypeVal.isCompact_preimage hΓ₁,
      fun X hX => ?_⟩
    obtain ⟨g, Y, hYΓ, hXY⟩ := hω₁Γ _ (hsub X hX)
    have hY0 : Y ∈ d.lie0 := by
      have := d.conj_mem_lie0 g⁻¹ (d.mem_lieZero.1 X.2)
      rw [hXY] at this
      simpa [mul_assoc] using this
    exact ⟨g, ⟨Y, hY0⟩, hYΓ, Subtype.ext (by rw [coe_adLie0]; exact hXY)⟩
  · -- injectivity modulo `A_G(F)`
    rintro _ ⟨X, rfl⟩ _ ⟨X', rfl⟩ a ha hfa
    have hv : expA F ((X : ↥d.lieZero) : d.ambient) =
        ((a : d.ambientˣ) : d.ambient) * expA F ((X' : ↥d.lieZero) : d.ambient) := by
      rw [← hfval X, ← hfval X', hfa]; rfl
    obtain ⟨hX1, w, -, hwX⟩ := X.2
    obtain ⟨hX'1, w', -, hwX'⟩ := X'.2
    obtain ⟨h, Y, hYP, -, hY1, hXY⟩ := hrep (X : ↥d.lieZero).2 hX1 hwX
    obtain ⟨h', Y', hY'P, hY'0, hY'1, hXY'⟩ := hrep (X' : ↥d.lieZero).2 hX'1 hwX'
    have hXX := eq_of_expA_eq_mul_AG_slice e₁ he₁ hW hω₁inv hOω₁ hVO hU (Ua := Ua)
      (fun Y hY => (hUa Y hY).1) (WFt := WFt) (fun t ht => ht) (Uc := Uc) (fun c hc => hc) hN
      (X := ((X : ↥d.lieZero) : d.ambient)) (X' := ((X' : ↥d.lieZero) : d.ambient))
      (X : ↥d.lieZero).2 (X' : ↥d.lieZero).2 (hsub X X.2) ⟨h, Y, hYP.2, hY1, hYP.1.1.1.2, hXY⟩
      ⟨h', Y', hY'P.1.1.1.1.1, hY'P.1.1.1.1.2, hY'P.2, hY'1, hY'P.1.1.1.2, d.lie0_le_lie hY'0,
        hXY'⟩ ha hv
    rw [Subtype.ext (Subtype.ext hXX)]
  · -- `A_G(F)·Ω₀ = A_G(F)·Ω₂`
    obtain ⟨K₂, hK₂, hK₂sub⟩ := exists_compact_conj_of_expHomeo e₂ he₂ hω₂lie hω₂c hω₂inv hΓ₂ hω₂Γ
    have hcl := d.isInvariantClopen_AG_mul hΩ₂o hΩ₂c hΩ₂inv hK₂ hK₂sub
    suffices e : (d.AG : Set ↥d.G) * Set.range f = (d.AG : Set ↥d.G) * Ω₂ by rw [e]; exact hcl
    apply Set.Subset.antisymm
    · rintro _ ⟨a, ha, _, ⟨X, rfl⟩, rfl⟩
      obtain ⟨hX1, w, hwK, hwX⟩ := X.2
      obtain ⟨b, hb, hbe⟩ := hsplit (X : ↥d.lieZero).2 hX1 hwK hwX
      have he : (e₂ ⟨_, hwX⟩ : ↥d.G) = b * f X := by
        apply Subtype.ext; apply Units.ext
        rw [he₂]
        change expA F (d.aL w + _) =
          ((b : d.ambientˣ) : d.ambient) * (((f X : ↥d.G) : d.ambientˣ) : d.ambient)
        rw [hbe, hfval]
      refine ⟨a * b⁻¹, d.AG.mul_mem ha (d.AG.inv_mem hb), _, (e₂ ⟨_, hwX⟩).2, ?_⟩
      show a * b⁻¹ * (e₂ ⟨_, hwX⟩ : ↥d.G) = a * f X
      rw [he]; group
    · rintro _ ⟨a, ha, y, hy, rfl⟩
      set Y : d.ambient := ((e₂.symm ⟨y, hy⟩ : ↥ω₂) : d.ambient) with hYdef
      have hYω₂ : Y ∈ ω₂ := (e₂.symm ⟨y, hy⟩).2
      have hyY : ((y : d.ambientˣ) : d.ambient) = expA F Y := by
        rw [hYdef, ← he₂, e₂.apply_symm_apply]
      obtain ⟨h, Y', hY'S, hYY'⟩ := hsmall₂ Y hYω₂
      have hYl : Y ∈ d.lie := hω₂lie hYω₂
      have hY'l : Y' ∈ d.lie := by
        have := d.conj_mem_lie h⁻¹ hYl
        rw [hYY'] at this
        simpa [mul_assoc] using this
      have hw : cw Y = cw Y' := by
        refine Prod.ext ?_ ?_
        · show Y.1 = Y'.1
          rw [hYY']; exact d.fst_conj_of_hypW hW h (d.fst_mem_evenOdd_of_mem_lie hY'l)
        · show (d.cenCoord Y).2 = (d.cenCoord Y').2
          rw [hYY', cenCoord_conj]
      obtain ⟨hd, -⟩ := d.slice_decomp hYl
      have hXe : Y - d.aL (cw Y') = ((0, Y.2 - algebraMap F _ (d.cenCoord Y).2) : d.ambient) := by
        rw [← hw]; refine Prod.ext ?_ ?_ <;> simp [aL, cw]
      have hX0 : Y - d.aL (cw Y') ∈ d.lie0 := by rw [hXe]; exact hd
      have hX1 : (Y - d.aL (cw Y')).1 = 0 := by rw [hXe]
      have hwX : d.aL (cw Y') + (Y - d.aL (cw Y')) ∈ ω₂ := by
        rw [add_sub_cancel]; exact hYω₂
      have hXω : (⟨_, hX0⟩ : ↥d.lieZero) ∈ ω := ⟨hX1, _, hY'S.1, hwX⟩
      obtain ⟨b, hb, hbe⟩ := hsplit hX0 hX1 hY'S.1 hwX
      have hyb : y = b * f ⟨_, hXω⟩ := by
        apply Subtype.ext; apply Units.ext
        show _ = ((b : d.ambientˣ) : d.ambient) * (((f _ : ↥d.G) : d.ambientˣ) : d.ambient)
        rw [hyY, hfval]
        rw [add_sub_cancel] at hbe
        exact hbe
      refine ⟨a * b, d.AG.mul_mem ha hb, f ⟨_, hXω⟩, ⟨_, rfl⟩, ?_⟩
      show a * b * f ⟨_, hXω⟩ = a * y
      rw [hyb, mul_assoc]
  · -- smallness
    rintro X ⟨hX1, w, -, hwX⟩
    obtain ⟨h, Y, hYP, -, -, hXY⟩ := hrep X.2 hX1 hwX
    exact ⟨h, Y, hYP.1.1.2, hXY⟩

end Construction

/-! ## Translates by `𝔲(F)` inside a slice neighbourhood -/

section AddUnip

/-- **`X + N ∈ ω ↔ X ∈ ω`** for `X ∈ 𝔭⁰(F)`, `N ∈ 𝔲(F)` with zero `W`-components, when `ω` is
closed, `G(F)`-invariant and open in the slice `{X_W = 0}` (`ω = slice ∩ U`, `U` open).  The
contraction `T` of `exists_tendsto_conj_liePar` sends `X + N` and `X` to the same limit `L`, which
lies in the slice; if one of them lies in `ω` then so does `L`, hence (`U` open, invariance) so does
the other.  The slice analogue of `IsLieDescentNbhd.add_lieUnip_mem_iff`. -/
theorem add_lieUnip_mem_iff_of_slice {ω U : Set ↥d.lieZero} (hU : IsOpen U)
    (hωU : ω = {X | ((X : ↥d.lieZero) : d.ambient).1 = 0} ∩ U) (hωc : IsClosed ω)
    (hinv : ∀ (g : ↥d.G) (X : ↥d.lieZero), X ∈ ω → d.adLie0 g X ∈ ω)
    (FW : IsotropicFlag d.QW) (FV : IsotropicFlag d.QV)
    {X : ↥d.lieZero} (hX : (X : d.ambient) ∈ d.liePar FW FV) (hX1 : (X : d.ambient).1 = 0)
    (N : ↥(d.lieUnip FW FV)) (hN1 : (N : d.ambient).1 = 0) :
    (⟨(X : d.ambient) + N, d.lie0.add_mem X.property
      (d.lieUnip_le_lie0 FW FV N.property)⟩ : ↥d.lieZero) ∈ ω ↔ X ∈ ω := by
  have hiff : ∀ (g : ↥d.G) (Y : ↥d.lieZero), d.adLie0 g Y ∈ ω ↔ Y ∈ ω := by
    refine fun g Y => ⟨fun h => ?_, hinv g Y⟩
    have e : d.adLie0 g⁻¹ (d.adLie0 g Y) = Y := by
      apply Subtype.ext
      simp only [coe_adLie0, Subgroup.coe_inv, inv_inv]
      simp [mul_assoc]
    rw [← e]; exact hinv _ _ h
  have hslice : ∀ (g : ↥d.G) (Y : ↥d.lieZero), ((Y : ↥d.lieZero) : d.ambient).1 = 0 →
      ((d.adLie0 g Y : ↥d.lieZero) : d.ambient).1 = 0 := by
    intro g Y hY
    rw [coe_adLie0, Prod.fst_mul, Prod.fst_mul, hY, mul_zero, zero_mul]
  obtain ⟨T, hT1, hT2⟩ := d.exists_tendsto_conj_liePar FW FV
  obtain ⟨L, hL⟩ := hT1 _ hX
  have hLmem : L ∈ d.lieZero :=
    d.isClosed_lieZero.mem_of_tendsto hL
      (Eventually.of_forall fun k => (d.adLie0 (T ^ k) X).property)
  set XN : ↥d.lieZero := ⟨(X : d.ambient) + N, d.lie0.add_mem X.property
    (d.lieUnip_le_lie0 FW FV N.property)⟩ with hXNdef
  have hXN1 : ((XN : ↥d.lieZero) : d.ambient).1 = 0 := by
    simp only [hXNdef, Prod.fst_add, hX1, hN1, add_zero]
  have hX' : Tendsto (fun k : ℕ => d.adLie0 (T ^ k) X) atTop (𝓝 ⟨L, hLmem⟩) := by
    rw [tendsto_subtype_rng]
    exact hL
  have hXN' : Tendsto (fun k : ℕ => d.adLie0 (T ^ k) XN) atTop (𝓝 ⟨L, hLmem⟩) := by
    rw [tendsto_subtype_rng]
    have := isTopologicalRing_of_moduleTopology F d.ambient
    have h := hL.add (hT2 _ N.property)
    rw [add_zero] at h
    refine h.congr fun k => ?_
    simp only [hXNdef, coe_adLie0, mul_add, add_mul]
  have key : ∀ {Y Y' : ↥d.lieZero}, ((Y' : ↥d.lieZero) : d.ambient).1 = 0 →
      Tendsto (fun k : ℕ => d.adLie0 (T ^ k) Y) atTop (𝓝 ⟨L, hLmem⟩) →
      Tendsto (fun k : ℕ => d.adLie0 (T ^ k) Y') atTop (𝓝 ⟨L, hLmem⟩) → Y ∈ ω → Y' ∈ ω := by
    intro Y Y' hY'1 hY hY' hYω
    have hLω : (⟨L, hLmem⟩ : ↥d.lieZero) ∈ ω :=
      hωc.mem_of_tendsto hY (Eventually.of_forall fun k => hinv _ _ hYω)
    have hLU : (⟨L, hLmem⟩ : ↥d.lieZero) ∈ U := by rw [hωU] at hLω; exact hLω.2
    obtain ⟨k, hk⟩ := (hY'.eventually (hU.mem_nhds hLU)).exists
    have : d.adLie0 (T ^ k) Y' ∈ ω := by
      rw [hωU]; exact ⟨hslice _ _ hY'1, hk⟩
    exact (hiff _ _).1 this
  exact ⟨key hX1 hXN' hX', key hXN1 hX' hXN'⟩

end AddUnip

/-! ## The slice map `so(V) → 𝔤⁰`, `X ↦ ad⁻¹(0, X)` -/

section SliceMap

/-- `(0, X) ∈ so(W) ⊕ so(V)` for `X ∈ so(V)`. -/
theorem pair_zero_mem_lie (X : ↥d.luoOf.soV) :
    d.luoOf.pair 0 (X : d.luoOf.EndV) ∈ d.luoOf.lie :=
  ⟨zero_mem _, X.2⟩

/-- The element `ad⁻¹(0, X)` of `𝔤⁰` has zero `W`-component. -/
theorem fst_toSO_symm_pair_zero (X : ↥d.luoOf.soV) :
    ((d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ : ↥d.lieZero) : d.ambient).1 = 0 := by
  set Y : ↥d.lieZero := d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ with hYdef
  have hY : d.toSOLin (Y : d.ambient) = d.luoOf.pair 0 (X : d.luoOf.EndV) := d.toSOLin_toSO_symm _
  have hY' : ((0, (Y : d.ambient).2) : d.ambient) ∈ d.lieZero :=
    ⟨(soSub d.QW).zero_mem, Y.2.2⟩
  have heq : d.toSOFun ⟨_, hY'⟩ = d.toSOFun Y := by
    apply Subtype.ext
    show d.toSOLin ((0, (Y : d.ambient).2) : d.ambient) = d.toSOLin (Y : d.ambient)
    rw [hY]
    refine Prod.ext ?_ ?_
    · show adV d.QW 0 = 0
      exact map_zero _
    · show adV d.QV (Y : d.ambient).2 = (X : d.luoOf.EndV)
      exact congrArg Prod.snd hY
  have := congrArg (fun Z : ↥d.lieZero => (Z : d.ambient).1) (d.toSO_bijective.1 heq)
  exact this.symm

/-- The slice map is additive. -/
theorem toSO_symm_pair_zero_add (X X' : ↥d.luoOf.soV) :
    ((d.toSO.symm ⟨_, d.pair_zero_mem_lie (X + X')⟩ : ↥d.lieZero) : d.ambient) =
      ((d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ : ↥d.lieZero) : d.ambient) +
        ((d.toSO.symm ⟨_, d.pair_zero_mem_lie X'⟩ : ↥d.lieZero) : d.ambient) := by
  have h : d.toSO.symm ⟨_, d.pair_zero_mem_lie (X + X')⟩ =
      d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ + d.toSO.symm ⟨_, d.pair_zero_mem_lie X'⟩ := by
    apply d.toSO.injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    show d.luoOf.pair 0 ((X : d.luoOf.EndV) + (X' : d.luoOf.EndV)) =
      d.toSOLin ((d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ : ↥d.lieZero) +
        (d.toSO.symm ⟨_, d.pair_zero_mem_lie X'⟩ : ↥d.lieZero) : d.ambient)
    rw [map_add, d.toSOLin_toSO_symm, d.toSOLin_toSO_symm]
    refine Prod.ext ?_ ?_
    · show (0 : Module.End F d.luoOf.W) = 0 + 0
      rw [add_zero]
    · rfl
  rw [h]; rfl

/-- The slice map is continuous. -/
theorem continuous_toSO_symm_pair_zero :
    Continuous fun X : ↥d.luoOf.soV => d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ := by
  rw [← coe_toSOCLE_symm]
  refine d.toSOCLE.symm.continuous.comp ?_
  refine Continuous.subtype_mk ?_ _
  let ι : d.luoOf.EndV →ₗ[F] d.luoOf.Amb :=
    LinearMap.inr F (Module.End F d.luoOf.W) (Module.End F d.luoOf.V)
  exact (IsModuleTopology.continuous_of_linearMap ι).comp continuous_subtypeVal

/-- The slice map is injective. -/
theorem toSO_symm_pair_zero_injective :
    Function.Injective fun X : ↥d.luoOf.soV => d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ := by
  intro X X' h
  have h1 := congrArg (fun Y => ((d.toSO Y : ↥d.luoOf.lie) : d.luoOf.Amb)) h
  simp only [Equiv.apply_symm_apply] at h1
  exact Subtype.ext (congrArg Prod.snd h1)

/-- The slice map is a closed embedding (left inverse `Y ↦ ad(Y)_V`). -/
theorem isClosedEmbedding_toSO_symm_pair_zero :
    IsClosedEmbedding fun X : ↥d.luoOf.soV => d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ := by
  have := t2Space_of_moduleTopology F d.ambient
  have := t2Space_of_moduleTopology F d.luoOf.Amb
  let r : ↥d.lieZero → ↥d.luoOf.soV := fun Z => ⟨(d.toSO Z : d.luoOf.Amb).2, (d.toSO Z).2.2⟩
  have hr : Continuous r := by
    refine Continuous.subtype_mk ?_ _
    let ℓ : d.luoOf.Amb →ₗ[F] Module.End F d.luoOf.V := d.luoOf.sndA.toLinearMap
    have hs : Continuous fun Y : d.luoOf.Amb => Y.2 := IsModuleTopology.continuous_of_linearMap ℓ
    exact hs.comp (continuous_subtypeVal.comp d.toSOCLE.continuous)
  refine Function.LeftInverse.isClosedEmbedding (f := r) (fun X => ?_) hr
    d.continuous_toSO_symm_pair_zero
  apply Subtype.ext
  show ((d.toSO (d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩) : d.luoOf.Amb)).2 = (X : d.luoOf.EndV)
  rw [Equiv.apply_symm_apply]
  rfl

/-- **The descended function on `so(V)` is a test function**: `φ(X) = f_ω(ad⁻¹(0, X))` for `f`
locally constant, `ω` closed, open in the slice, with `exp` a homeomorphism of `ω` onto `Ω₀`, and
`f_ω` compactly supported (`exists_hasCompactSupport_liftLie`). -/
theorem isTestFn_liftLie_slice {ω U : Set ↥d.lieZero} {Ω₀ : Set ↥d.G} (hU : IsOpen U)
    (hωU : ω = {X | ((X : ↥d.lieZero) : d.ambient).1 = 0} ∩ U) (hωc : IsClosed ω)
    (e : ↥ω ≃ₜ ↥Ω₀) (he : ∀ X : ↥ω,
      ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient))
    {f : ↥d.G → ℂ} (hf : IsLocallyConstant f) (hcs : HasCompactSupport (d.liftLie ω f)) :
    IsTestFn fun X : ↥d.luoOf.soV => d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩) := by
  set σ : ↥d.luoOf.soV → ↥d.lieZero := fun X => d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ with hσ
  have hσc : Continuous σ := d.continuous_toSO_symm_pair_zero
  refine ⟨?_, hcs.comp_isClosedEmbedding d.isClosedEmbedding_toSO_symm_pair_zero⟩
  set S : Set ↥d.luoOf.soV := σ ⁻¹' ω with hSdef
  have hSo : IsOpen S := by
    have : S = σ ⁻¹' U := by
      ext X
      simp only [hSdef, Set.mem_preimage, hωU, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨d.fst_toSO_symm_pair_zero X, h⟩⟩
    rw [this]; exact hU.preimage hσc
  have hSc : IsClosed S := hωc.preimage hσc
  set ψ : ↥S → ℂ := fun X => f ((e ⟨σ X, X.2⟩ : ↥Ω₀) : ↥d.G) with hψ
  have hψc : IsLocallyConstant ψ :=
    hf.comp_continuous (continuous_subtypeVal.comp (e.continuous.comp
      ((hσc.comp continuous_subtypeVal).subtype_mk _)))
  have hlift : ∀ X : ↥S, d.liftLie ω f (σ X) = ψ X := fun X => d.liftLie_eq f X.2 (he ⟨σ X, X.2⟩)
  rw [IsLocallyConstant.iff_exists_open]
  intro X
  by_cases hX : X ∈ S
  · refine ⟨Subtype.val '' {v : ↥S | ψ v = ψ ⟨X, hX⟩},
      hSo.isOpenMap_subtypeVal _ (hψc.isOpen_fiber _), ⟨⟨X, hX⟩, rfl, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    show d.liftLie ω f (σ v) = d.liftLie ω f (σ X)
    rw [hlift v, show σ X = σ (⟨X, hX⟩ : ↥S) from rfl, hlift ⟨X, hX⟩]
    exact hv
  · refine ⟨Sᶜ, hSc.isOpen_compl, hX, fun X' hX' => ?_⟩
    show d.liftLie ω f (σ X') = d.liftLie ω f (σ X)
    rw [d.liftLie_of_notMem f hX', d.liftLie_of_notMem f hX]

end SliceMap

/-! ## Very cuspidality of the descended function -/

section VeryCuspidal

/-- The trivial isotropic flag `0` of `W`. -/
private def flagW₀ : IsotropicFlag d.QW where
  len := 0
  sub _ := ⊥
  sub_zero := rfl
  strictMono i j h := by
    have hi := i.2
    have hj := j.2
    rw [Fin.lt_def] at h
    omega
  isotropic _ u hu := by
    rw [(Submodule.mem_bot F).1 hu]; exact map_zero _

private theorem eq_zero_of_mem_endFlagUnip_flagW₀ {A : Module.End F (Fin d.m → F)}
    (hA : A ∈ LuoDatum.endFlagUnip d.flagW₀) : A = 0 := by
  refine LinearMap.ext fun v => ?_
  have h := hA.2 v (by
    show v ∈ (bform d.QW).orthogonal ⊥
    refine LinearMap.BilinForm.mem_orthogonal_iff.2 fun u hu => ?_
    rw [(Submodule.mem_bot F).1 hu]
    exact LinearMap.map_zero₂ _ _)
  exact (Submodule.mem_bot F).1 h

/-- `𝔲` of the parabolic `GSpin(W) × P_V` of `so(W) ⊕ so(V)` is `0 ⊕ 𝔲_V`. -/
private def lieUnipV₀CLE (FV : IsotropicFlag d.QV) :
    ↥(d.luoOf.lieUnip d.flagW₀ FV) ≃L[F] ↥(d.luoOf.lieUnipV FV) :=
  haveI := t2Space_of_moduleTopology F d.luoOf.Amb
  haveI := isTopologicalRing_of_moduleTopology F d.luoOf.Amb
  haveI := IsModuleTopology.toContinuousSMul F d.luoOf.Amb
  haveI := t2Space_of_moduleTopology F d.luoOf.EndV
  haveI := IsModuleTopology.toContinuousSMul F d.luoOf.EndV
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun N => ⟨(N : d.luoOf.Amb).2, N.2.1.2, N.2.2.2⟩
      invFun := fun N => ⟨d.luoOf.pair 0 (N : d.luoOf.EndV),
        ⟨zero_mem _, N.2.1⟩,
        (show (0 : Module.End F d.luoOf.W) ∈ LuoDatum.endFlagUnip d.flagW₀ from zero_mem _), N.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun N => by
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        exact (d.eq_zero_of_mem_endFlagUnip_flagW₀ N.2.2.1).symm
      right_inv := fun N => rfl }

/-- **The descended function is very cuspidal** (Waldspurger 2010 §6.1, §8.2): for `ω` closed,
open in the slice, `G(F)`-invariant, with `exp` a homeomorphism onto `Ω₀`, and `f` continuous and
strongly cuspidal, `φ(X) = f_ω(ad⁻¹(0, X))` is very cuspidal on `so(V)`.  A proper parabolic
`P_V` of `SO(V)` gives the proper parabolic `GSpin(W) × P_V` of `G` (whose `W`-flag is `0`); its
`𝔲` is `0 ⊕ 𝔲_V`, and `∫_{𝔲(F)} f_ω(X + N) dN = 0` (`integral_liftLie_eq_zero_of_expHomeo`,
with `X + 𝔲(F) ⊆ ω` by `add_lieUnip_mem_iff_of_slice`). -/
theorem isVeryCuspidal_liftLie_slice {ω U : Set ↥d.lieZero} {Ω₀ : Set ↥d.G} (hU : IsOpen U)
    (hωU : ω = {X | ((X : ↥d.lieZero) : d.ambient).1 = 0} ∩ U) (hωc : IsClosed ω)
    (hinv : ∀ (g : ↥d.G) (X : ↥d.lieZero), X ∈ ω → d.adLie0 g X ∈ ω)
    (e : ↥ω ≃ₜ ↥Ω₀) (he : ∀ X : ↥ω,
      ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) = expA F ((X : ↥d.lieZero) : d.ambient))
    {f : ↥d.G → ℂ} (hfc : Continuous f) (hcusp : IsStronglyCuspidal d f)
    (htest : IsTestFn fun X : ↥d.luoOf.soV =>
      d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩)) :
    d.luoOf.IsVeryCuspidal fun X : ↥d.luoOf.soV =>
      d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩) := by
  set σ : ↥d.luoOf.soV → ↥d.lieZero := fun X => d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩ with hσ
  refine ⟨htest, fun FV hFV X hX μ hμ => ?_⟩
  have := t2Space_of_moduleTopology F d.luoOf.EndV
  have := isTopologicalRing_of_moduleTopology F d.luoOf.EndV
  have : BorelSpace ↥(d.luoOf.lieUnipV FV) := ⟨rfl⟩
  -- integrability: `N ↦ X + N` is a closed embedding
  have hint : Integrable (fun N : ↥(d.luoOf.lieUnipV FV) => d.liftLie ω f
      (σ ⟨(X : d.luoOf.EndV) + N, d.luoOf.soV.add_mem X.2 (Submodule.mem_inf.1 N.2).1⟩)) μ := by
    set m : ↥(d.luoOf.lieUnipV FV) → ↥d.luoOf.soV :=
      fun N => ⟨(X : d.luoOf.EndV) + N, d.luoOf.soV.add_mem X.2 (Submodule.mem_inf.1 N.2).1⟩
    have hUc : IsClosed (d.luoOf.lieUnipV FV : Set d.luoOf.EndV) :=
      Submodule.isClosed_of_finiteDimensional _
    have hVc : IsClosed (d.luoOf.soV : Set d.luoOf.EndV) :=
      Submodule.isClosed_of_finiteDimensional d.luoOf.soV.toSubmodule
    have hcomp : IsClosedEmbedding ((Subtype.val : ↥d.luoOf.soV → d.luoOf.EndV) ∘ m) :=
      (Homeomorph.addLeft (X : d.luoOf.EndV)).isClosedEmbedding.comp hUc.isClosedEmbedding_subtypeVal
    have hme : IsClosedEmbedding m :=
      (IsClosedEmbedding.of_comp_iff hVc.isClosedEmbedding_subtypeVal).1 hcomp
    exact (htest.1.continuous.comp hme.continuous).integrable_of_hasCompactSupport
      (htest.2.comp_isClosedEmbedding hme)
  refine ⟨hint, ?_⟩
  -- the parabolic `GSpin(W) × P_V`
  have hprop : d.luoOf.IsProperFlagPair d.flagW₀ FV := by
    obtain ⟨g, hg, hn⟩ := hFV
    refine ⟨d.luoOf.inrU g, ⟨?_, hg⟩, fun h => hn h.2⟩
    show d.luoOf.unitFst (d.luoOf.inrU g) ∈ LuoDatum.SOu d.luoOf.QW
    have : d.luoOf.unitFst (d.luoOf.inrU g) = 1 := Units.ext rfl
    rw [this]; exact one_mem _
  have hP : d.IsProperFlagPair d.flagW₀ FV := d.isProperFlagPair_of_luoOf hprop
  set E : ↥(d.lieUnip d.flagW₀ FV) ≃L[F] ↥(d.luoOf.lieUnipV FV) :=
    (d.toSOUnipCLE d.flagW₀ FV).trans (d.lieUnipV₀CLE FV) with hE
  have hEs : ∀ N : ↥(d.luoOf.lieUnipV FV), ((E.symm N : ↥(d.lieUnip d.flagW₀ FV)) : d.ambient) =
      ((σ ⟨N, (Submodule.mem_inf.1 N.2).1⟩ : ↥d.lieZero) : d.ambient) := fun N => by
    rw [hE, ContinuousLinearEquiv.symm_trans_apply]
    rfl
  set X' : ↥d.lieZero := σ X with hX'def
  have hX'1 : ((X' : ↥d.lieZero) : d.ambient).1 = 0 := d.fst_toSO_symm_pair_zero X
  have hX'P : (X' : d.ambient) ∈ d.liePar d.flagW₀ FV := by
    refine (d.mem_liePar_iff X').2 ?_
    rw [hX'def, hσ]
    simp only
    rw [d.toSOLin_toSO_symm]
    exact ⟨d.pair_zero_mem_lie X,
      (show (0 : Module.End F d.luoOf.W) ∈ LuoDatum.endFlagStab d.flagW₀ from zero_mem _),
      (Submodule.mem_inf.1 hX).2⟩
  have hkey : ∀ N : ↥(d.luoOf.lieUnipV FV),
      d.liftLie ω f (σ ⟨(X : d.luoOf.EndV) + N, d.luoOf.soV.add_mem X.2
        (Submodule.mem_inf.1 N.2).1⟩) =
      d.liftLie ω f ⟨(X' : d.ambient) + (E.symm N : d.ambient), d.lie0.add_mem X'.2
        (d.lieUnip_le_lie0 _ _ (E.symm N).2)⟩ := by
    intro N
    congr 1
    apply Subtype.ext
    show _ = (X' : d.ambient) + ((E.symm N : ↥(d.lieUnip d.flagW₀ FV)) : d.ambient)
    rw [hEs]
    exact d.toSO_symm_pair_zero_add X ⟨N, (Submodule.mem_inf.1 N.2).1⟩
  have hN1 : ∀ N : ↥(d.luoOf.lieUnipV FV), ((E.symm N : ↥(d.lieUnip d.flagW₀ FV)) :
      d.ambient).1 = 0 := fun N => by rw [hEs]; exact d.fst_toSO_symm_pair_zero _
  have hmemiff := fun N => d.add_lieUnip_mem_iff_of_slice hU hωU hωc hinv d.flagW₀ FV hX'P hX'1
    (E.symm N) (hN1 N)
  rw [show (∫ N : ↥(d.luoOf.lieUnipV FV), d.liftLie ω f
      (σ ⟨(X : d.luoOf.EndV) + N, d.luoOf.soV.add_mem X.2 (Submodule.mem_inf.1 N.2).1⟩) ∂μ) =
      ∫ N, d.liftLie ω f ⟨(X' : d.ambient) + (E.symm N : d.ambient), d.lie0.add_mem X'.2
        (d.lieUnip_le_lie0 _ _ (E.symm N).2)⟩ ∂μ from integral_congr_ae
      (Eventually.of_forall hkey)]
  let _ : MeasurableSpace ↥(d.lieUnip d.flagW₀ FV) := d.instMeasurableSpaceLieUnip _ _
  have : BorelSpace ↥(d.lieUnip d.flagW₀ FV) := ⟨rfl⟩
  by_cases hXω : X' ∈ ω
  · have : (μ.map E.symm).IsAddHaarMeasure := E.symm.isAddHaarMeasure_map μ
    have h0 := d.integral_liftLie_eq_zero_of_expHomeo e he hfc hcusp hP hXω hX'P
      (fun N' => by
        have := (hmemiff (E N')).2 hXω
        simpa using this) (μ.map E.symm)
    rw [show Measure.map (⇑E.symm) μ = Measure.map (⇑E.symm.toHomeomorph) μ from rfl,
      E.symm.toHomeomorph.measurableEmbedding.integral_map] at h0
    exact h0
  · have hz : ∀ N : ↥(d.luoOf.lieUnipV FV), d.liftLie ω f ⟨(X' : d.ambient) +
        (E.symm N : d.ambient), d.lie0.add_mem X'.2 (d.lieUnip_le_lie0 _ _ (E.symm N).2)⟩ = 0 :=
      fun N => d.liftLie_of_notMem f fun h => hXω ((hmemiff N).1 h)
    simp only [hz, integral_zero]

end VeryCuspidal

/-! ## The descended data: `Ω` and the very cuspidal `φ` -/

section Assembly

/-- **The neighbourhood `Ω` and the very cuspidal functions `φ` of the descent when `W` is a
hyperbolic plane** (Thesis §12.4; Waldspurger 2010 §3.1, §6.1, §8.2).  For every neighbourhood
`ω₀` of `0` there are a slice neighbourhood `ω ⊆ 𝔤⁰(F)` (`exists_sliceNbhd_of_hypW`) and
`Ω₀ = exp(ω)` such that `Ω = A_G(F)·Ω₀` is an invariant clopen neighbourhood of `1`, `ω` has the
properties of `exists_sliceNbhd_of_hypW` (zero `W`-components, open in the slice, closed,
invariant, compact modulo conjugation, `exp` a homeomorphism onto `Ω₀` injective modulo `A_G(F)`,
conjugate into `ω₀`), and for every `f ∈ 𝒞_scusp(G, χ⁻¹)` the
function `φ(X) = f_ω(ad⁻¹(0, X))` on `so(V)(F)` is very cuspidal (`isTestFn_liftLie_slice`,
`isVeryCuspidal_liftLie_slice`). -/
theorem exists_hypW_veryCuspidal_descent (hW : IsHypPlane d.QW) (χ : CentralCharOn d)
    {ω₀ : Set d.ambient} (hω₀ : ω₀ ∈ 𝓝 (0 : d.ambient)) :
    ∃ (ω : Set ↥d.lieZero) (Ω₀ : Set ↥d.G),
      IsInvariantClopen d ((d.AG : Set ↥d.G) * Ω₀) ∧ (1 : ↥d.G) ∈ (d.AG : Set ↥d.G) * Ω₀ ∧
      (∀ X ∈ ω, ((X : ↥d.lieZero) : d.ambient).1 = 0) ∧
      (∃ U : Set ↥d.lieZero, IsOpen U ∧ ω = {X | ((X : ↥d.lieZero) : d.ambient).1 = 0} ∩ U) ∧
      IsClosed ω ∧ (0 : ↥d.lieZero) ∈ ω ∧
      (∀ (g : ↥d.G) (X : ↥d.lieZero), X ∈ ω → d.adLie0 g X ∈ ω) ∧
      (∃ Γ : Set ↥d.lieZero, IsCompact Γ ∧ ∀ X ∈ ω, ∃ g : ↥d.G, ∃ Y ∈ Γ, X = d.adLie0 g Y) ∧
      (∃ e : ↥ω ≃ₜ ↥Ω₀, ∀ X : ↥ω,
        ((((e X : ↥Ω₀) : ↥d.G) : d.ambientˣ) : d.ambient) =
          expA F ((X : ↥d.lieZero) : d.ambient)) ∧
      (∀ g ∈ Ω₀, ∀ g' ∈ Ω₀, ∀ a ∈ d.AG, g = a * g' → g = g') ∧
      d.IsConjSmall ω₀ ω ∧
      ∀ f ∈ ScuspTestFn d χ, d.luoOf.IsVeryCuspidal fun X : ↥d.luoOf.soV =>
        d.liftLie ω f (d.toSO.symm ⟨_, d.pair_zero_mem_lie X⟩) := by
  obtain ⟨ω₁, hω₁, hcs⟩ := d.exists_hasCompactSupport_liftLie
  obtain ⟨ω, Ω₀, hω1, ⟨U, hU, hωU⟩, hωc, h0, hinv, hΓ, ⟨e, he⟩, hinj, hcl, hsmall⟩ :=
    d.exists_sliceNbhd_of_hypW hW (Filter.inter_mem hω₀ hω₁)
  have h1 : (1 : ↥d.G) ∈ (d.AG : Set ↥d.G) * Ω₀ := by
    have h0' := he ⟨0, h0⟩
    rw [show (((⟨0, h0⟩ : ↥ω) : ↥d.lieZero) : d.ambient) = 0 from rfl,
      expA_zero_eq_one] at h0'
    have h1 : ((e ⟨0, h0⟩ : ↥Ω₀) : ↥d.G) = 1 := Subtype.ext (Units.ext h0')
    exact ⟨1, d.AG.one_mem, _, h1 ▸ (e ⟨0, h0⟩).2, one_mul _⟩
  refine ⟨ω, Ω₀, hcl, h1, hω1, ⟨U, hU, hωU⟩, hωc, h0, hinv, hΓ, ⟨e, he⟩, hinj,
    hsmall.of_inter_left, fun f hf => ?_⟩
  have hcs' := hcs ω Ω₀ hωc ⟨e, he⟩ hsmall.of_inter_right f hf.2.2.1
  exact d.isVeryCuspidal_liftLie_slice hU hωU hωc hinv e he hf.1.continuous hf.2.2.2
    (d.isTestFn_liftLie_slice hU hωU hωc e he hf.1 hcs')

end Assembly

/-! ## `Lie(A_G) = gspin(W) ⊕ F·(0, 1)`: public forms -/

section PublicAG

/-- **The slice decomposition**: for `Y ∈ 𝔤`, `Y = (Y_W, t·1) + (0, Y_V − t·1)` with
`(0, Y_V − t·1) ∈ 𝔤⁰`, `t` the `V`-scalar coordinate of `Y`. -/
theorem slice_decomp_of_mem_lie {Y : d.ambient} (hY : Y ∈ d.lie) :
    ((0, Y.2 - algebraMap F _ (d.cenCoord Y).2) : d.ambient) ∈ d.lie0 ∧
      Y = ((Y.1, algebraMap F _ (d.cenCoord Y).2) : d.ambient) +
        ((0, Y.2 - algebraMap F _ (d.cenCoord Y).2) : d.ambient) :=
  d.slice_decomp hY

/-- `(w, t·1)` commutes with every element of `𝔤` when `w` is even (`W` a hyperbolic plane). -/
theorem commute_pair_algebraMap_of_hypW (hW : IsHypPlane d.QW) {w : CliffordAlgebra d.QW}
    (hw : w ∈ evenOdd d.QW 0) (t : F) {Y : d.ambient} (hY : Y ∈ d.lie) :
    Commute ((w, algebraMap F _ t) : d.ambient) Y :=
  d.aL_commute hW (w := (w, t)) hw hY

/-- **`e^{(w, t·1)} ∈ A_G(F)` for `(w, t) ∈ gspin(W) × F` near `0`** (`W` a hyperbolic plane). -/
theorem eventually_expA_pair_algebraMap_mem_AG (hW : IsHypPlane d.QW) :
    ∀ᶠ w in 𝓝 (0 : CliffordAlgebra d.QW × F), w.1 ∈ gspin d.QW →
      ∃ a ∈ d.AG, ((a : d.ambientˣ) : d.ambient) =
        expA F ((w.1, algebraMap F _ w.2) : d.ambient) :=
  d.eventually_expA_aL_mem_AG hW

/-- Conjugation by `G(F)` fixes `(w, t·1)` for `w` even (`W` a hyperbolic plane). -/
theorem conj_pair_algebraMap_add (hW : IsHypPlane d.QW) (g : ↥d.G) {w : CliffordAlgebra d.QW}
    (hw : w ∈ evenOdd d.QW 0) (t : F) (Y : d.ambient) :
    ((g : d.ambientˣ) : d.ambient) * (((w, algebraMap F _ t) : d.ambient) + Y) *
        ((g⁻¹ : d.ambientˣ) : d.ambient) =
      ((w, algebraMap F _ t) : d.ambient) +
        ((g : d.ambientˣ) : d.ambient) * Y * ((g⁻¹ : d.ambientˣ) : d.ambient) :=
  d.conj_aL_add hW g (w := (w, t)) hw Y

/-- **`e^{(w, t·1) + g Y g⁻¹} = e^{(w, t·1)} e^{g Y g⁻¹}`** for `w` even, `(w, t·1)` small and
`Y ∈ 𝔤` small (`W` a hyperbolic plane). -/
theorem exists_nhds_expA_pair_algebraMap_add_conj (hW : IsHypPlane d.QW) :
    ∃ U ∈ 𝓝 (0 : d.ambient), ∀ w : CliffordAlgebra d.QW × F, w.1 ∈ evenOdd d.QW 0 →
      ((w.1, algebraMap F _ w.2) : d.ambient) ∈ U → ∀ (h : ↥d.G), ∀ Y ∈ U, Y ∈ d.lie →
        expA F (((w.1, algebraMap F _ w.2) : d.ambient) +
            ((h : d.ambientˣ) : d.ambient) * Y * ((h⁻¹ : d.ambientˣ) : d.ambient)) =
          expA F ((w.1, algebraMap F _ w.2) : d.ambient) *
            expA F (((h : d.ambientˣ) : d.ambient) * Y * ((h⁻¹ : d.ambientˣ) : d.ambient)) :=
  d.exists_nhds_expA_aL_add_conj hW

/-- The `V`-scalar coordinate of `(w, t·1) + X` is `t` for `X ∈ 𝔤⁰`. -/
theorem cenCoord_snd_pair_algebraMap_add {w : CliffordAlgebra d.QW} {t : F} {X : d.ambient}
    (hX : X ∈ d.lie0) : (d.cenCoord (((w, algebraMap F _ t) : d.ambient) + X)).2 = t :=
  d.cenCoord_snd_aL_add (w := (w, t)) hX

/-- **`e^{(T, 0)} ∈ A_G(F)` for `T ∈ gspin(W)` near `0`** when `W` is a hyperbolic plane
(`GSpin(W)` is central in `G`): the case `t = 0` of `eventually_expA_pair_algebraMap_mem_AG`. -/
theorem eventually_expA_fst_mem_AG (hW : IsHypPlane d.QW) :
    ∀ᶠ T in 𝓝 (0 : CliffordAlgebra d.QW), T ∈ gspin d.QW →
      ∃ a ∈ d.AG, ((a : d.ambientˣ) : d.ambient) = expA F ((T, 0) : d.ambient) := by
  have hc : Tendsto (fun T : CliffordAlgebra d.QW => ((T, 0) : CliffordAlgebra d.QW × F))
      (𝓝 0) (𝓝 0) := by
    have := (continuous_id.prodMk (continuous_const (y := (0 : F)))).tendsto
      (0 : CliffordAlgebra d.QW)
    simp only [id] at this
    rwa [Prod.mk_zero_zero] at this
  filter_upwards [hc.eventually (d.eventually_expA_pair_algebraMap_mem_AG hW)] with T hT hTg
  obtain ⟨a, ha, he⟩ := hT hTg
  refine ⟨a, ha, he.trans ?_⟩
  simp

/-- **`e^{(T, 0) + g Y g⁻¹} = e^{(T, 0)} e^{g Y g⁻¹}`** for `T` even, `(T, 0)` small and `Y ∈ 𝔤`
small (`W` a hyperbolic plane): the case `t = 0` of `exists_nhds_expA_pair_algebraMap_add_conj`. -/
theorem exists_nhds_expA_fst_add_conj (hW : IsHypPlane d.QW) :
    ∃ U ∈ 𝓝 (0 : d.ambient), ∀ T : CliffordAlgebra d.QW, T ∈ evenOdd d.QW 0 →
      ((T, 0) : d.ambient) ∈ U → ∀ (h : ↥d.G), ∀ Y ∈ U, Y ∈ d.lie →
        expA F (((T, 0) : d.ambient) +
            ((h : d.ambientˣ) : d.ambient) * Y * ((h⁻¹ : d.ambientˣ) : d.ambient)) =
          expA F ((T, 0) : d.ambient) *
            expA F (((h : d.ambientˣ) : d.ambient) * Y * ((h⁻¹ : d.ambientˣ) : d.ambient)) := by
  obtain ⟨U, hU, h⟩ := d.exists_nhds_expA_pair_algebraMap_add_conj hW
  refine ⟨U, hU, fun T hT hTU g Y hY hYl => ?_⟩
  have e : ((T, algebraMap F (CliffordAlgebra d.QV) 0) : d.ambient) = ((T, 0) : d.ambient) := by
    simp
  have := h (T, 0) hT (by rw [e]; exact hTU) g Y hY hYl
  rwa [e] at this

end PublicAG

end GGPData

end GSpinGGP
