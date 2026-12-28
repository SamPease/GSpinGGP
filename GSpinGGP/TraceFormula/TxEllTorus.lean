/-
Copyright (c) 2026 Samantha Pease. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GSpinGGP.TraceFormula.TxMeasure

/-!
# Elliptic maximal tori of `T_x` and the integrand of the elliptic Weyl formula on `T_x`

Let `x ∈ GSpin(W)(F)` be semisimple and `T_x = torusOf x` (`TraceFormula/TxHarmonic.lean`), a
connected reductive group.  Beuzart-Plessis (Astérisque 418, §1.7, p. 32) writes integrals over
`Γ(G)` as `Σ_{T ∈ 𝒯(G)} |W(G,T)|⁻¹ ∫_{T(F)}`, `𝒯(G)` a set of representatives of the
`G(F)`-conjugacy classes of maximal tori.  For `G = T_x` and strongly cuspidal functions only the
elliptic maximal tori contribute (BP Lemma 5.2.1(iii), p. 109).  This file names them and the
integrand.

* `TxEllTorus x`: the subgroups `T_x(F) ∩ Z(t)`, `t ∈ txEllRegSet x`, i.e. the `F`-points of the
  centralizers in `T_x` of the elliptic regular elements (these centralizers are the elliptic
  maximal tori of `T_x` when `x` is semisimple and `A_{T_x} = G_m`, i.e. `txEllRegSet x` is
  nonempty: the centralizer of a regular semisimple element is a maximal torus, connected because
  the derived group of `T_x` is simply connected).
* `TxEllTorusConj`, `TxEllTorusClass`: `T_x(F)`-conjugacy and its classes.
* `txExt`: extension by zero from `T_x(F)` to `GSpin(W)(F)`.
* `txEllProd a b`: `t ↦ D^{T_x}(t) a(t) b(t)` on the elliptic regular set `txEllRegSet x`, and `0`
  off it (`weylDisc` for `𝔱_x`).
* `txEllIntegrand f₁ f₂`: `txEllProd` for `a = θ_{f₁}`, `b = θ_{f₂}` (`txThetaEll`).

No statement about these objects is made here; they are used by the axiom
`bp_thm_5_5_1_iv_tx_ell` (`Literature/TxHarmonic.lean`).
-/

noncomputable section

open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace GSpinGGP

namespace GGPData

variable {F : Type} [NontriviallyNormedField F] [LocalField F]
variable (d : GGPData F) (x : ↥(GSpin d.QW))

/-- **Elliptic maximal tori of `T_x`**: the subgroups `T_x(F) ∩ Z(t)` of `GSpin(W)(F)` for
`t ∈ txEllRegSet x` (the centralizer in `T_x(F)` of an elliptic regular element). -/
def TxEllTorus : Type :=
  {S : Subgroup ↥(GSpin d.QW) // ∃ t ∈ d.txEllRegSet x,
    S = d.torusOf x ⊓ Subgroup.centralizer {((t : ↥(d.torusOf x)) : ↥(GSpin d.QW))}}

/-- `T_x(F)`-conjugacy of elliptic maximal tori: `S₂ = t S₁ t⁻¹` for some `t ∈ T_x(F)`. -/
def TxEllTorusConj (S₁ S₂ : d.TxEllTorus x) : Prop :=
  ∃ t : ↥(d.torusOf x), S₂.val = S₁.val.map (MulAut.conj (t : ↥(GSpin d.QW))).toMonoidHom

/-- `𝒯_ell(T_x)`: the `T_x(F)`-conjugacy classes of elliptic maximal tori of `T_x`. -/
def TxEllTorusClass : Type := Quot (d.TxEllTorusConj x)

variable {d x} in
theorem le_torusOf_of_txEllTorus (S : d.TxEllTorus x) : S.val ≤ d.torusOf x := by
  obtain ⟨t, -, h⟩ := S.property
  rw [h]
  exact inf_le_left

open Classical in
/-- Extension by zero of a function on `T_x(F)` to `GSpin(W)(F)`. -/
def txExt (φ : ↥(d.torusOf x) → ℂ) (g : ↥(GSpin d.QW)) : ℂ :=
  if h : g ∈ d.torusOf x then φ ⟨g, h⟩ else 0

variable {d x} in
@[simp] theorem txExt_of_mem (φ : ↥(d.torusOf x) → ℂ) (t : ↥(d.torusOf x)) :
    d.txExt x φ t = φ t := by
  classical
  simp [txExt]

/-- **`t ↦ D^{T_x}(t) a(t) b(t)` on the elliptic regular set of `T_x(F)`, and `0` off it**, with
`D^{T_x} = weylDisc` for `𝔱_x`: the integrand over the elliptic maximal tori `S` of `T_x`, where
`θ_f` is defined at regular elements only (Beuzart-Plessis, Astérisque 418, §5.2, p. 109).

On an elliptic maximal torus `S` of `T_x` the regular elements are `S(F) ∩ txEllRegSet x`: for
`s ∈ S(F)` regular in `T_x` the centralizer of `s` in `T_x` is `S`, compact modulo `F^×`; the
converse holds as `txEllRegSet x` consists of regular elements.

The same definition for `F` `p`-adic, real or complex. -/
def txEllProd (a b : ↥(d.torusOf x) → ℂ) : ↥(d.torusOf x) → ℂ :=
  (d.txEllRegSet x).indicator fun t =>
    (weylDisc (d.lieTx x) ((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) : ℂ) *
      a t * b t

variable {d x} in
theorem txEllProd_of_mem (a b : ↥(d.torusOf x) → ℂ) {t : ↥(d.torusOf x)}
    (ht : t ∈ d.txEllRegSet x) :
    d.txEllProd x a b t =
      (weylDisc (d.lieTx x) ((d.txAmbEquiv x t : ↥(d.txAmb x)) : (CliffordAlgebra d.QW)ˣ) : ℂ) *
        a t * b t :=
  Set.indicator_of_mem ht _

variable {d x} in
theorem txEllProd_of_notMem (a b : ↥(d.torusOf x) → ℂ) {t : ↥(d.torusOf x)}
    (ht : t ∉ d.txEllRegSet x) : d.txEllProd x a b t = 0 :=
  Set.indicator_of_notMem ht _

variable {d x} in
/-- `txEllProd x a b` is supported on the elliptic regular set and on the supports of `a`, `b`. -/
theorem of_txEllProd_ne_zero {a b : ↥(d.torusOf x) → ℂ} {t : ↥(d.torusOf x)}
    (h : d.txEllProd x a b t ≠ 0) : t ∈ d.txEllRegSet x ∧ a t ≠ 0 ∧ b t ≠ 0 := by
  obtain ⟨ht, h⟩ := Set.indicator_apply_ne_zero.1 h
  exact ⟨ht, right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

section Ultrametric

variable [IsUltrametricDist F]

/-- `t ↦ D^{T_x}(t) θ_{f₁}(t) θ_{f₂}(t)` on the elliptic regular set of `T_x(F)`, and `0` off it
(`txEllProd`), with `θ_{fᵢ} = txThetaEll`, Beuzart-Plessis' `θ_f` at elliptic regular points.

Non-archimedean only through the measure of `txThetaEll`; the real counterpart is the same
expression. -/
def txEllIntegrand {F : Type} [NontriviallyNormedField F] [LocalField F] [IsUltrametricDist F]
    (d : GGPData F) (x : ↥(GSpin d.QW)) (f₁ f₂ : ↥(d.torusOf x) → ℂ) : ↥(d.torusOf x) → ℂ :=
  d.txEllProd x (d.txThetaEll x f₁) (d.txThetaEll x f₂)

variable {d x} in
theorem txEllIntegrand_zero_left (f₂ : ↥(d.torusOf x) → ℂ) :
    d.txEllIntegrand x 0 f₂ = 0 := by
  funext t
  simp [txEllIntegrand, txEllProd, txThetaEll_zero]

end Ultrametric

end GGPData

end GSpinGGP
