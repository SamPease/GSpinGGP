/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.DescentNbhd
import GSpinGGP.TraceFormula.Lie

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

The construction is that of `exists_isLieDescentNbhd` with the centre `𝔷` replaced by
`Lie(A_G) = gspin(W) ⊕ F·(0, 1)`: the `W`-component of an element of `𝔤` is fixed by conjugation
(`C⁺(W)` is commutative), so it plays the role of a central coordinate.
-/

noncomputable section

open Topology Filter Module CliffordAlgebra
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
  refine Prod.ext ?_ ?_ <;> simp [aL, cenAlg_eq]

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

/-- For `W` a hyperbolic plane, `V` is not (`dim V = dim W + 2r + 1`). -/
theorem not_isHypPlane_QV_of_hypW (hW : IsHypPlane d.QW) : ¬ IsHypPlane d.QV := fun h => by
  have h1 := h.1
  have h2 := hW.1
  simp only [GGPData.V, Module.finrank_prod, Module.finrank_fin_fun] at h1 h2
  omega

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
      unfold splitCentralGSpin
      rw [ite_eq_right_of_eq_false _ _ (eq_false (d.not_isHypPlane_QV_of_hypW hW))]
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
    refine Prod.ext ?_ ?_ <;> simp [aL, cenAlg_eq]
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

end GGPData

end GSpinGGP
